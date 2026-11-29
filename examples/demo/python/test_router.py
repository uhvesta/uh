from risk import RiskPolicy
from router import ChannelOption, PaymentRouter


def _default_router() -> PaymentRouter:
    channels = [
        ChannelOption(name="acme_us_primary", region="US", fee_bps=190, priority=1),
        ChannelOption(name="acme_eu_primary", region="DE", fee_bps=210, priority=1),
        ChannelOption(name="acme_global_fallback", region="GLOBAL", fee_bps=285, priority=5),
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
