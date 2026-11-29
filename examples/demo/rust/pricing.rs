use crate::pipeline::OrderItem;

const CROSS_BORDER_UPLIFT_BPS: i64 = 125;
const MIN_CROSS_BORDER_SURCHARGE_CENTS: i64 = 50;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SurchargeBreakdown {
    pub base_fee_cents: i64,
    pub cross_border_fee_cents: i64,
    pub total_surcharge_cents: i64,
}

pub fn compute_subtotal(items: &[OrderItem]) -> i64 {
    items
        .iter()
        .map(|item| item.unit_price_cents.saturating_mul(item.quantity))
        .sum()
}

pub fn compute_taxable_subtotal(items: &[OrderItem]) -> i64 {
    items
        .iter()
        .filter(|item| item.taxable)
        .map(|item| item.unit_price_cents.saturating_mul(item.quantity))
        .sum()
}

/// Computes `amount * bps / 10_000` using half-up rounding instead of truncation.
pub fn round_bps_amount(amount_cents: i64, bps: i64) -> i64 {
    if amount_cents == 0 || bps == 0 {
        return 0;
    }
    let scaled = amount_cents.saturating_mul(bps);
    if scaled >= 0 {
        (scaled + 5_000) / 10_000
    } else {
        (scaled - 5_000) / 10_000
    }
}

pub fn apply_tier_discount(subtotal_cents: i64, merchant_tier: u8) -> i64 {
    if subtotal_cents <= 0 {
        return 0;
    }
    let discount_bps: i64 = match merchant_tier {
        0 => 0,
        1 => 150,
        2 => 275,
        _ => 400,
    };
    let discount = round_bps_amount(subtotal_cents, discount_bps);
    subtotal_cents - discount
}

pub fn compute_surcharge_breakdown(
    amount_cents: i64,
    fee_bps: u32,
    cross_border: bool,
) -> SurchargeBreakdown {
    if amount_cents <= 0 {
        return SurchargeBreakdown {
            base_fee_cents: 0,
            cross_border_fee_cents: 0,
            total_surcharge_cents: 0,
        };
    }
    let base_fee_cents = round_bps_amount(amount_cents, i64::from(fee_bps));
    let cross_border_fee_cents = if cross_border {
        round_bps_amount(amount_cents, CROSS_BORDER_UPLIFT_BPS)
            .max(MIN_CROSS_BORDER_SURCHARGE_CENTS)
    } else {
        0
    };
    SurchargeBreakdown {
        base_fee_cents,
        cross_border_fee_cents,
        total_surcharge_cents: base_fee_cents + cross_border_fee_cents,
    }
}

pub fn compute_surcharge(amount_cents: i64, fee_bps: u32, cross_border: bool) -> i64 {
    compute_surcharge_breakdown(amount_cents, fee_bps, cross_border).total_surcharge_cents
}

pub fn estimate_fx_spread(amount_cents: i64, spread_bps: u32) -> i64 {
    if amount_cents <= 0 || spread_bps == 0 {
        return 0;
    }
    round_bps_amount(amount_cents, i64::from(spread_bps))
}

/// Rounds `amount_cents` to the nearest multiple of `step` using half-away-from-zero semantics.
pub fn round_minor_units(amount_cents: i64, step: i64) -> i64 {
    if step <= 1 {
        return amount_cents;
    }
    let half = step / 2;
    if amount_cents >= 0 {
        ((amount_cents + half) / step) * step
    } else {
        ((amount_cents - half) / step) * step
    }
}
