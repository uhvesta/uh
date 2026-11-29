import Foundation

public extension CheckoutSession {
    func formattedSummary() -> String {
        let major = amountCents / 100
        let minor = abs(amountCents % 100)
        let paddedMinor = minor < 10 ? "0\(minor)" : "\(minor)"
        return "[\(sessionId)] merchant=\(merchantId) total=\(major).\(paddedMinor) \(currency) status=\(status.rawValue)"
    }

    func canRetry(nowEpoch: Int64, maxAttempts: Int = 3) -> Bool {
        if status == .settled || status == .authorized {
            return false
        }
        if attemptCount >= maxAttempts {
            return false
        }
        let expiresAt = createdAtEpoch + ttlSeconds
        if nowEpoch >= expiresAt {
            return false
        }
        return amountCents > 0
    }
}
