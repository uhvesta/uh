use crate::pricing::{
    apply_tier_discount, compute_subtotal, compute_surcharge, estimate_fx_spread,
    round_minor_units,
};

const MAX_RECONCILE_DEPTH: u32 = 16;

pub trait FeeCalculator {
    fn fee_bps(&self, merchant_tier: u8) -> u32;
    fn fixed_fee_cents(&self, merchant_tier: u8) -> i64;
}

pub struct StandardFeeCalculator;

impl FeeCalculator for StandardFeeCalculator {
    fn fee_bps(&self, merchant_tier: u8) -> u32 {
        match merchant_tier {
            0 => 290,
            1 => 240,
            2 => 195,
            _ => 165,
        }
    }

    fn fixed_fee_cents(&self, merchant_tier: u8) -> i64 {
        match merchant_tier {
            0 => 30,
            1 => 25,
            _ => 15,
        }
    }
}

pub struct EnterpriseFeeCalculator {
    pub volume_rebate_bps: u32,
}

impl FeeCalculator for EnterpriseFeeCalculator {
    fn fee_bps(&self, merchant_tier: u8) -> u32 {
        let base = match merchant_tier {
            0 => 250,
            1 => 200,
            _ => 150,
        };
        base.saturating_sub(self.volume_rebate_bps).max(75)
    }

    fn fixed_fee_cents(&self, _merchant_tier: u8) -> i64 {
        10
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OrderItem {
    pub sku: &'static str,
    pub unit_price_cents: i64,
    pub quantity: i64,
    pub taxable: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MerchantProfile {
    pub merchant_id: &'static str,
    pub tier: u8,
    pub cross_border: bool,
    pub settlement_step: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SettlementSummary {
    pub merchant_id: &'static str,
    pub gross_cents: i64,
    pub discounted_cents: i64,
    pub surcharge_cents: i64,
    pub net_cents: i64,
    pub effective_bps: u32,
    pub reconciled_depth: u32,
}

/// Top-level checkout batch entrypoint (edited while orchestrate_settlement stays untouched -> bridge hop!).
pub fn process_checkout_batch(
    items: &[OrderItem],
    profile: &MerchantProfile,
) -> SettlementSummary {
    let gross_cents = compute_subtotal(items);
    if items.is_empty() || gross_cents <= 0 {
        return SettlementSummary {
            merchant_id: profile.merchant_id,
            gross_cents: 0,
            discounted_cents: 0,
            surcharge_cents: 0,
            net_cents: 0,
            effective_bps: 0,
            reconciled_depth: 0,
        };
    }

    let calc: Box<dyn FeeCalculator> = if profile.tier >= 3 {
        Box::new(EnterpriseFeeCalculator {
            volume_rebate_bps: 25,
        })
    } else {
        Box::new(StandardFeeCalculator)
    };
    let net_cents = orchestrate_settlement(items, profile, calc.as_ref());
    let discounted_cents = apply_tier_discount(gross_cents, profile.tier);
    let surcharge_cents = net_cents.saturating_sub(discounted_cents);
    let effective_bps = ((surcharge_cents.max(0) * 10_000) / gross_cents) as u32;
    let reconciled_depth = reconcile_a((gross_cents - net_cents).abs(), 0);
    SettlementSummary {
        merchant_id: profile.merchant_id,
        gross_cents,
        discounted_cents,
        surcharge_cents,
        net_cents,
        effective_bps,
        reconciled_depth,
    }
}

/// Intermediate orchestrator that bridges checkout entrypoints to pricing leaf helpers.
/// Left intentionally unchanged in refactor commits to demonstrate bridge hops.
pub fn orchestrate_settlement(
    items: &[OrderItem],
    profile: &MerchantProfile,
    calc: &dyn FeeCalculator,
) -> i64 {
    let subtotal = compute_subtotal(items);
    let discounted = apply_tier_discount(subtotal, profile.tier);
    let fee_bps = calc.fee_bps(profile.tier);
    let fixed_fee = calc.fixed_fee_cents(profile.tier);
    let surcharge = compute_surcharge(discounted, fee_bps, profile.cross_border) + fixed_fee;
    let fx_spread = if profile.cross_border {
        estimate_fx_spread(discounted, 45)
    } else {
        0
    };
    round_minor_units(discounted + surcharge + fx_spread, profile.settlement_step)
}

/// Mutual recursion SCC: alternates debit/credit ledger balancing steps.
pub fn reconcile_a(delta_cents: i64, depth: u32) -> u32 {
    if delta_cents <= 0 || depth >= MAX_RECONCILE_DEPTH {
        return depth;
    }
    let next_delta = if delta_cents % 2 == 0 {
        delta_cents / 2
    } else {
        delta_cents - 1
    };
    reconcile_b(next_delta, depth + 1)
}

pub fn reconcile_b(delta_cents: i64, depth: u32) -> u32 {
    if delta_cents <= 1 || depth >= MAX_RECONCILE_DEPTH {
        return depth;
    }
    let adjusted = delta_cents.saturating_sub(2);
    reconcile_a(adjusted, depth + 1)
}
