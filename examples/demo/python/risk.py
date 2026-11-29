from dataclasses import dataclass, field
from typing import FrozenSet


@dataclass(frozen=True)
class RiskPolicy:
    max_single_tx_cents: int = 250_000
    max_cross_border_cents: int = 100_000
    require_review_above_cents: int = 150_000
    max_hourly_velocity: int = 20
    domestic_country: str = "US"
    blocked_countries: FrozenSet[str] = field(default_factory=lambda: frozenset({"KP", "SY"}))
    high_risk_threshold: int = 70


@dataclass(frozen=True)
class RiskAssessment:
    score: int
    decision: str
    reason: str
    cross_border: bool = False


def is_cross_border(country_code: str, domestic_country: str) -> bool:
    return country_code.strip().upper() != domestic_country.strip().upper()


def score_velocity(recent_tx_count: int, max_hourly_velocity: int) -> int:
    if recent_tx_count <= 0:
        return 0
    if recent_tx_count >= max_hourly_velocity:
        return 60
    ratio = recent_tx_count / max(max_hourly_velocity, 1)
    return int(ratio * 45)


def evaluate_risk(
    policy: RiskPolicy,
    amount_cents: int,
    country_code: str,
    recent_tx_count: int = 0,
) -> RiskAssessment:
    normalized = country_code.strip().upper()
    cross_border = is_cross_border(normalized, policy.domestic_country)

    if normalized in policy.blocked_countries:
        return RiskAssessment(
            score=100,
            decision="BLOCK",
            reason=f"blocked_country:{normalized}",
            cross_border=cross_border,
        )

    if amount_cents <= 0:
        return RiskAssessment(
            score=100,
            decision="BLOCK",
            reason="invalid_amount",
            cross_border=cross_border,
        )

    if cross_border and amount_cents > policy.max_cross_border_cents:
        return RiskAssessment(
            score=95,
            decision="BLOCK",
            reason="cross_border_limit_exceeded",
            cross_border=True,
        )

    score = score_velocity(recent_tx_count, policy.max_hourly_velocity)
    if cross_border:
        score += 15
    if amount_cents > policy.max_single_tx_cents:
        score += 45
    elif amount_cents > policy.max_single_tx_cents // 2:
        score += 20

    if score >= policy.high_risk_threshold or amount_cents >= policy.require_review_above_cents:
        return RiskAssessment(
            score=min(score, 100),
            decision="REVIEW",
            reason="high_risk_score",
            cross_border=cross_border,
        )

    return RiskAssessment(
        score=score,
        decision="ALLOW",
        reason="within_policy",
        cross_border=cross_border,
    )
