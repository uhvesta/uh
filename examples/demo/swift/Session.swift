import Foundation

public enum SessionStatus: String {
    case pending
    case authorized
    case settled
    case failed
    case expired
}

public struct CheckoutSession {
    public let sessionId: String
    public let merchantId: String
    public let amountCents: Int64
    public let currency: String
    public let createdAtEpoch: Int64
    public let ttlSeconds: Int64
    public var attemptCount: Int
    public var status: SessionStatus

    public init(
        sessionId: String,
        merchantId: String,
        amountCents: Int64,
        currency: String,
        createdAtEpoch: Int64,
        ttlSeconds: Int64 = 900,
        attemptCount: Int = 0,
        status: SessionStatus = .pending
    ) {
        self.sessionId = sessionId
        self.merchantId = merchantId
        self.amountCents = amountCents
        self.currency = currency
        self.createdAtEpoch = createdAtEpoch
        self.ttlSeconds = ttlSeconds
        self.attemptCount = attemptCount
        self.status = status
    }
}

public extension CheckoutSession {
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

public final class SessionManager {
    private var sessions: [String: CheckoutSession] = [:]

    public init() {}

    public func createSession(
        sessionId: String,
        merchantId: String,
        amountCents: Int64,
        currency: String,
        nowEpoch: Int64
    ) -> CheckoutSession {
        let session = CheckoutSession(
            sessionId: sessionId,
            merchantId: merchantId,
            amountCents: amountCents,
            currency: currency,
            createdAtEpoch: nowEpoch
        )
        sessions[sessionId] = session
        return session
    }

    public func recordAttempt(sessionId: String, nowEpoch: Int64, succeeded: Bool) -> SessionStatus {
        guard var session = sessions[sessionId] else {
            return .failed
        }
        if !session.canRetry(nowEpoch: nowEpoch) {
            session.status = .expired
            sessions[sessionId] = session
            return session.status
        }
        session.attemptCount += 1
        session.status = succeeded ? .authorized : .failed
        sessions[sessionId] = session
        return session.status
    }

    public func markExpiredSessions(nowEpoch: Int64) -> Int {
        var expiredCount = 0
        for (id, var session) in sessions {
            if session.status == .pending && nowEpoch >= (session.createdAtEpoch + session.ttlSeconds) {
                session.status = .expired
                sessions[id] = session
                expiredCount += 1
            }
        }
        return expiredCount
    }

    public func isExpired(sessionId: String, nowEpoch: Int64) -> Bool {
        guard let session = sessions[sessionId] else {
            return true
        }
        return nowEpoch >= (session.createdAtEpoch + session.ttlSeconds)
    }

    public func activeCount(nowEpoch: Int64) -> Int {
        return sessions.values.filter { session in
            session.status == .pending && nowEpoch < (session.createdAtEpoch + session.ttlSeconds)
        }.count
    }
}
