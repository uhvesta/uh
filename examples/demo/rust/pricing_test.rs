use crate::pipeline::{MerchantProfile, OrderItem, process_checkout_batch};
use crate::pricing::{
    apply_tier_discount, compute_subtotal, compute_surcharge, compute_surcharge_breakdown,
    compute_taxable_subtotal, estimate_fx_spread, round_bps_amount, round_minor_units,
};

fn sample_items() -> Vec<OrderItem> {
    vec![
        OrderItem {
            sku: "sku_widget_a",
            unit_price_cents: 1250,
            quantity: 2,
            taxable: true,
        },
        OrderItem {
            sku: "sku_digital_b",
            unit_price_cents: 500,
            quantity: 1,
            taxable: false,
        },
    ]
}

#[test]
fn test_compute_subtotal() {
    let items = sample_items();
    assert_eq!(compute_subtotal(&items), 3000);
    assert_eq!(compute_taxable_subtotal(&items), 2500);
}

#[test]
fn test_apply_tier_discount() {
    assert_eq!(apply_tier_discount(10_000, 0), 10_000);
    assert_eq!(apply_tier_discount(10_000, 1), 9_850);
    assert_eq!(apply_tier_discount(10_000, 2), 9_725);
    assert_eq!(apply_tier_discount(10_000, 3), 9_600);
}

#[test]
fn test_round_minor_units_half_up() {
    assert_eq!(round_minor_units(1500, 100), 1500);
    assert_eq!(round_minor_units(1549, 100), 1500);
    assert_eq!(round_minor_units(1550, 100), 1600);
    assert_eq!(round_minor_units(1599, 100), 1600);
    assert_eq!(round_minor_units(-1549, 100), -1500);
    assert_eq!(round_minor_units(-1550, 100), -1600);
    assert_eq!(round_minor_units(1500, 1), 1500);
}

#[test]
fn test_round_bps_amount_edges() {
    assert_eq!(round_bps_amount(0, 250), 0);
    assert_eq!(round_bps_amount(333, 150), 5);
    assert_eq!(round_bps_amount(100, 50), 1);
    assert_eq!(round_bps_amount(-100, 50), -1);
}

#[test]
fn test_compute_surcharge_domestic_and_cross_border() {
    let domestic = compute_surcharge_breakdown(10_000, 290, false);
    assert_eq!(domestic.base_fee_cents, 290);
    assert_eq!(domestic.cross_border_fee_cents, 0);
    assert_eq!(domestic.total_surcharge_cents, 290);

    // Small cross-border order hits minimum floor of 50 cents.
    let small_intl = compute_surcharge_breakdown(1_000, 290, true);
    assert_eq!(small_intl.base_fee_cents, 29);
    assert_eq!(small_intl.cross_border_fee_cents, 50);
    assert_eq!(small_intl.total_surcharge_cents, 79);

    // Large cross-border order uses percentage uplift (125 bps).
    assert_eq!(compute_surcharge(20_000, 240, true), 480 + 250);
}

#[test]
fn test_fx_spread_and_checkout_batch_settlement() {
    assert_eq!(estimate_fx_spread(10_000, 45), 45);
    let profile = MerchantProfile {
        merchant_id: "merch_acme",
        tier: 1,
        cross_border: true,
        settlement_step: 5,
    };
    let summary = process_checkout_batch(&sample_items(), &profile);
    assert_eq!(summary.gross_cents, 3000);
    assert!(summary.net_cents > summary.discounted_cents);
    assert_eq!(summary.net_cents % 5, 0);
}
