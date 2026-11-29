use crate::pipeline::OrderItem;
use crate::pricing::{
    apply_tier_discount, compute_subtotal, compute_taxable_subtotal, round_minor_units,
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
fn test_round_minor_units_exact() {
    assert_eq!(round_minor_units(1500, 100), 1500);
    assert_eq!(round_minor_units(1500, 1), 1500);
}
