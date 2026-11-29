import Foundation

public extension CheckoutSession {
    func formattedSummary() -> String {
        let major = amountCents / 100
        let minor = abs(amountCents % 100)
        let paddedMinor = minor < 10 ? "0\(minor)" : "\(minor)"
        return "[\(sessionId)] merchant=\(merchantId) total=\(major).\(paddedMinor) \(currency) status=\(status.rawValue)"
    }

    func remainingSeconds(nowEpoch: Int64) -> Int64 {
        let expiresAt = createdAtEpoch + ttlSeconds
        return max(0, expiresAt - nowEpoch)
    }
}
