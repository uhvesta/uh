use crate::pipeline::OrderItem;

const CROSS_BORDER_UPLIFT_BPS: i64 = 125;
const MIN_CROSS_BORDER_SURCHARGE_CENTS: i64 = 50;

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
    let discount = (subtotal_cents * discount_bps) / 10_000;
    subtotal_cents - discount
}

pub fn compute_surcharge(amount_cents: i64, fee_bps: u32, cross_border: bool) -> i64 {
    if amount_cents <= 0 {
        return 0;
    }
    let base_fee = (amount_cents * i64::from(fee_bps)) / 10_000;
    if !cross_border {
        return base_fee;
    }
    let cross_border_fee =
        ((amount_cents * CROSS_BORDER_UPLIFT_BPS) / 10_000).max(MIN_CROSS_BORDER_SURCHARGE_CENTS);
    base_fee + cross_border_fee
}

pub fn estimate_fx_spread(amount_cents: i64, spread_bps: u32) -> i64 {
    if amount_cents <= 0 || spread_bps == 0 {
        return 0;
    }
    (amount_cents * i64::from(spread_bps)) / 10_000
}

pub fn round_minor_units(amount_cents: i64, step: i64) -> i64 {
    if step <= 1 {
        return amount_cents;
    }
    // Bug: truncates toward zero instead of half-up rounding.
    (amount_cents / step) * step
}
