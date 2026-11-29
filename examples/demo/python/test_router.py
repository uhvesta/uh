from risk import RiskPolicy
from router import ChannelOption, PaymentRouter


def _default_router() -> PaymentRouter:
    channels = [
        ChannelOption(
            name="acme_us_primary",
            region="US",
            fee_bps=190,
            priority=1,
            supports_cross_border=False,
        ),
        ChannelOption(
            name="acme_eu_primary",
            region="DE",
            fee_bps=210,
            priority=1,
            supports_cross_border=True,
        ),
        ChannelOption(
            name="acme_global_fallback",
            region="GLOBAL",
            fee_bps=285,
            priority=5,
            supports_cross_border=True,
        ),
    ]
    return PaymentRouter(policy=RiskPolicy(), channels=channels)


def test_select_channel_domestic() -> None:
    router = _default_router()
    decision = router.select_channel(
        amount_cents=15_000,
        currency="USD",
        country_code="US",
        recent_tx_count=2,
    )
    assert decision.channel == "acme_us_primary"
    assert decision.assessment.decision == "ALLOW"
    assert decision.route_key == "us:acme_us_primary:USD"
    assert decision.estimated_fee_cents == 285


def test_select_channel_blocked() -> None:
    router = _default_router()
    decision = router.select_channel(
        amount_cents=5_000,
        currency="USD",
        country_code="KP",
        recent_tx_count=0,
    )
    assert decision.channel == "none"
    assert decision.assessment.decision == "BLOCK"


def test_select_channel_cross_border_limit() -> None:
    router = _default_router()
    allowed = router.select_channel(
        amount_cents=40_000,
        currency="EUR",
        country_code="DE",
        recent_tx_count=1,
    )
    assert allowed.channel == "acme_eu_primary"
    assert allowed.assessment.cross_border is True
    assert allowed.assessment.decision == "ALLOW"

    blocked = router.select_channel(
        amount_cents=120_000,
        currency="EUR",
        country_code="DE",
        recent_tx_count=1,
    )
    assert blocked.assessment.decision == "BLOCK"
    assert blocked.assessment.reason == "cross_border_limit_exceeded"


def test_route_batch() -> None:
    router = _default_router()
    decisions = router.route_batch(
        [
            (10_000, "USD", "US"),
            (20_000, "EUR", "DE"),
            (180_000, "USD", "US"),
        ]
    )
    assert len(decisions) == 3
    assert decisions[0].assessment.decision == "ALLOW"
    assert decisions[1].assessment.cross_border is True
    assert decisions[2].assessment.decision == "REVIEW"
