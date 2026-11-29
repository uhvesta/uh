from dataclasses import dataclass, field
from typing import FrozenSet


@dataclass(frozen=True)
class RiskPolicy:
    max_single_tx_cents: int = 250_000
    max_hourly_velocity: int = 20
    blocked_countries: FrozenSet[str] = field(default_factory=lambda: frozenset({"KP", "SY"}))
    high_risk_threshold: int = 70


@dataclass(frozen=True)
class RiskAssessment:
    score: int
    decision: str
    reason: str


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
    if normalized in policy.blocked_countries:
        return RiskAssessment(score=100, decision="BLOCK", reason=f"blocked_country:{normalized}")

    if amount_cents <= 0:
        return RiskAssessment(score=100, decision="BLOCK", reason="invalid_amount")

    score = score_velocity(recent_tx_count, policy.max_hourly_velocity)
    if amount_cents > policy.max_single_tx_cents:
        score += 45
    elif amount_cents > policy.max_single_tx_cents // 2:
        score += 20

    if score >= policy.high_risk_threshold:
        return RiskAssessment(score=min(score, 100), decision="REVIEW", reason="high_risk_score")

    return RiskAssessment(score=score, decision="ALLOW", reason="within_policy")
