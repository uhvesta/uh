use crate::pricing::{
    apply_tier_discount, compute_subtotal, compute_surcharge, estimate_fx_spread,
    round_minor_units,
};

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
    pub reconciled_depth: u32,
}

/// Top-level checkout batch entrypoint.
pub fn process_checkout_batch(
    items: &[OrderItem],
    profile: &MerchantProfile,
) -> SettlementSummary {
    let calc = StandardFeeCalculator;
    let gross_cents = compute_subtotal(items);
    let net_cents = orchestrate_settlement(items, profile, &calc);
    let discounted_cents = apply_tier_discount(gross_cents, profile.tier);
    let surcharge_cents = net_cents.saturating_sub(discounted_cents);
    let reconciled_depth = reconcile_a((gross_cents - net_cents).abs(), 0);
    SettlementSummary {
        merchant_id: profile.merchant_id,
        gross_cents,
        discounted_cents,
        surcharge_cents,
        net_cents,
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
    if delta_cents <= 0 || depth >= 12 {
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
    if delta_cents <= 1 || depth >= 12 {
        return depth;
    }
    let adjusted = delta_cents.saturating_sub(2);
    reconcile_a(adjusted, depth + 1)
}
