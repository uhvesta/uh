from dataclasses import dataclass
from functools import wraps
from typing import Callable, Iterable, List, Tuple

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
    supports_cross_border: bool = True


@dataclass(frozen=True)
class RouteDecision:
    channel: str
    route_key: str
    assessment: RiskAssessment
    estimated_fee_cents: int = 0


def format_route_key(region: str, channel: str, currency: str) -> str:
    return f"{region.lower()}:{channel.lower()}:{currency.upper()}"


class PaymentRouter:
    def __init__(self, policy: RiskPolicy, channels: List[ChannelOption]) -> None:
        self._policy = policy
        self._channels = list(channels)

    def _rank_channels(self, region: str, cross_border: bool = False) -> List[ChannelOption]:
        eligible = [
            c
            for c in self._channels
            if (not cross_border or c.supports_cross_border)
        ]
        matching = [c for c in eligible if c.region == region]
        candidates = matching if matching else eligible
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
                estimated_fee_cents=0,
            )

        ranked = self._rank_channels(country_code.upper(), cross_border=assessment.cross_border)
        chosen = ranked[0]
        fee_cents = (amount_cents * chosen.fee_bps) // 10_000
        return RouteDecision(
            channel=chosen.name,
            route_key=format_route_key(chosen.region, chosen.name, currency),
            assessment=assessment,
            estimated_fee_cents=fee_cents,
        )

    def route_batch(
        self,
        requests: Iterable[Tuple[int, str, str]],
    ) -> List[RouteDecision]:
        decisions: List[RouteDecision] = []
        for idx, (amount_cents, currency, country_code) in enumerate(requests):
            decisions.append(
                self.select_channel(
                    amount_cents=amount_cents,
                    currency=currency,
                    country_code=country_code,
                    recent_tx_count=idx,
                )
            )
        return decisions

    def estimate_fee_breakdown(self, amount_cents: int, region: str) -> Tuple[str, int]:
        ranked = self._rank_channels(region)
        chosen = ranked[0]
        fee_cents = (amount_cents * chosen.fee_bps) // 10_000
        return chosen.name, fee_cents
