from dataclasses import dataclass
from functools import wraps
from typing import Callable, List, Tuple

from risk import RiskAssessment, RiskPolicy, evaluate_risk


def trace_route(fn: Callable):
    @wraps(fn)
    def wrapper(*args, **kwargs):
        return fn(*args, **kwargs)

    return wrapper


@dataclass(frozen=True)
class ChannelOption:
    name: str
    region: str
    fee_bps: int
    priority: int


@dataclass(frozen=True)
class RouteDecision:
    channel: str
    route_key: str
    assessment: RiskAssessment


def format_route_key(region: str, channel: str, currency: str) -> str:
    return f"{region.lower()}:{channel.lower()}:{currency.upper()}"


class PaymentRouter:
    def __init__(self, policy: RiskPolicy, channels: List[ChannelOption]) -> None:
        self._policy = policy
        self._channels = list(channels)

    def _rank_channels(self, region: str) -> List[ChannelOption]:
        matching = [c for c in self._channels if c.region == region]
        candidates = matching if matching else list(self._channels)
        return sorted(candidates, key=lambda c: (c.priority, c.fee_bps, c.name))

    @trace_route
    def select_channel(
        self,
        amount_cents: int,
        currency: str,
        country_code: str,
        recent_tx_count: int = 0,
    ) -> RouteDecision:
        assessment = evaluate_risk(
            self._policy,
            amount_cents=amount_cents,
            country_code=country_code,
            recent_tx_count=recent_tx_count,
        )
        if assessment.decision == "BLOCK":
            return RouteDecision(
                channel="none",
                route_key=format_route_key("blocked", "reject", currency),
                assessment=assessment,
            )

        ranked = self._rank_channels(country_code.upper())
        chosen = ranked[0]
        return RouteDecision(
            channel=chosen.name,
            route_key=format_route_key(chosen.region, chosen.name, currency),
            assessment=assessment,
        )

    def estimate_fee_breakdown(self, amount_cents: int, region: str) -> Tuple[str, int]:
        ranked = self._rank_channels(region)
        chosen = ranked[0]
        fee_cents = (amount_cents * chosen.fee_bps) // 10_000
        return chosen.name, fee_cents
