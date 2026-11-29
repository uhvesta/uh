//! Swift standard library, Foundation and platform SDK names.

/// Returns `true` if `name` is a Swift standard library / Apple SDK / platform module.
pub(crate) fn is_module(name: &str) -> bool {
    matches!(
        name,
        "Swift"
            | "Foundation"
            | "FoundationEssentials"
            | "CoreFoundation"
            | "Dispatch"
            | "Darwin"
            | "Glibc"
            | "Musl"
            | "Android"
            | "Bionic"
            | "WASILibc"
            | "CRT"
            | "WinSDK"
            | "ucrt"
            | "Combine"
            | "SwiftUI"
            | "UIKit"
            | "AppKit"
            | "WatchKit"
            | "TVUIKit"
            | "CoreGraphics"
            | "CoreData"
            | "CoreLocation"
            | "CoreML"
            | "CoreImage"
            | "CoreAudio"
            | "CoreVideo"
            | "CoreMedia"
            | "AVFoundation"
            | "AVKit"
            | "Metal"
            | "QuartzCore"
            | "Security"
            | "CryptoKit"
            | "Network"
            | "OSLog"
            | "os"
            | "Observation"
            | "SwiftData"
            | "RegexBuilder"
            | "Synchronization"
            | "Testing"
            | "XCTest"
            | "UniformTypeIdentifiers"
            | "WebKit"
            | "MapKit"
            | "StoreKit"
            | "CloudKit"
            | "UserNotifications"
            | "ObjectiveC"
            | "PhotosUI"
            | "Photos"
            | "Speech"
            | "NaturalLanguage"
            | "Vision"
            | "LocalAuthentication"
            | "AuthenticationServices"
            | "SafariServices"
            | "EventKit"
            | "Contacts"
            | "HealthKit"
            | "WidgetKit"
            | "ActivityKit"
            | "AppIntents"
            | "BackgroundTasks"
            | "Accelerate"
            | "PackagePlugin"
            | "_Concurrency"
            | "_StringProcessing"
    )
}

/// Returns `true` if `name` is a free function of the Swift standard library.
pub(crate) fn is_builtin_function(name: &str) -> bool {
    matches!(
        name,
        "print"
            | "debugPrint"
            | "dump"
            | "fatalError"
            | "precondition"
            | "preconditionFailure"
            | "assert"
            | "assertionFailure"
            | "min"
            | "max"
            | "abs"
            | "zip"
            | "stride"
            | "sequence"
            | "repeatElement"
            | "swap"
            | "numericCast"
            | "unsafeBitCast"
            | "unsafeDowncast"
            | "withUnsafePointer"
            | "withUnsafeMutablePointer"
            | "withUnsafeBytes"
            | "withUnsafeMutableBytes"
            | "withUnsafeTemporaryAllocation"
            | "withExtendedLifetime"
            | "withoutActuallyEscaping"
            | "withTaskGroup"
            | "withThrowingTaskGroup"
            | "withCheckedContinuation"
            | "withCheckedThrowingContinuation"
            | "withUnsafeContinuation"
            | "withUnsafeThrowingContinuation"
            | "withTaskCancellationHandler"
            | "isKnownUniquelyReferenced"
            | "type"
            | "readLine"
            | "NSLog"
            | "autoreleasepool"
            | "dispatchMain"
    )
}

/// Returns `true` if `name` is a standard library, Foundation, Apple SDK or `XCTest` type or global.
pub(crate) fn is_type(name: &str) -> bool {
    is_core_type(name)
        || is_core_protocol(name)
        || is_foundation_type(name)
        || is_platform_sdk_type(name)
        || is_xctest_name(name)
}

/// Returns `true` if `name` is a standard library generic collection/optional type whose
/// element type is extracted syntactically by the core.
pub(crate) fn is_collection_type(name: &str) -> bool {
    matches!(
        name,
        "Array" | "ArraySlice" | "ContiguousArray" | "Set" | "Dictionary" | "Optional"
    )
}

/// Returns `true` if `name` is a Swift standard library protocol that must not be synthesized
/// as a concrete workspace `TypeDecl` (synthesizing a protocol like `IteratorProtocol` would
/// fan out `.next()` to every unrelated conforming iterator in the workspace).
pub(crate) fn is_stdlib_protocol(name: &str) -> bool {
    matches!(
        name,
        "IteratorProtocol"
            | "Sequence"
            | "Collection"
            | "BidirectionalCollection"
            | "RandomAccessCollection"
            | "MutableCollection"
            | "RangeReplaceableCollection"
            | "AsyncSequence"
            | "AsyncIteratorProtocol"
            | "Equatable"
            | "Hashable"
            | "Comparable"
            | "Strideable"
            | "Numeric"
            | "SignedNumeric"
            | "BinaryInteger"
            | "FixedWidthInteger"
            | "UnsignedInteger"
            | "SignedInteger"
            | "FloatingPoint"
            | "BinaryFloatingPoint"
            | "AdditiveArithmetic"
            | "Codable"
            | "Encodable"
            | "Decodable"
            | "Sendable"
            | "CustomStringConvertible"
            | "CustomDebugStringConvertible"
            | "LosslessStringConvertible"
            | "RawRepresentable"
            | "CaseIterable"
            | "OptionSet"
            | "SetAlgebra"
    )
}

/// Standard-library protocols that `ty` conforms to, for resolving workspace protocol-extension
/// methods on stdlib receivers (`String`, `Substring`, `Array`, `Set`, `Dictionary`, ...).
pub(crate) fn supertypes(ty: &str) -> &'static [&'static str] {
    match ty {
        "String" => &[
            "StringProtocol",
            "BidirectionalCollection",
            "Collection",
            "Sequence",
            "RangeReplaceableCollection",
            "LosslessStringConvertible",
            "CustomStringConvertible",
            "Comparable",
            "Hashable",
            "Equatable",
        ],
        "Substring" => &[
            "StringProtocol",
            "BidirectionalCollection",
            "Collection",
            "Sequence",
            "RangeReplaceableCollection",
            "CustomStringConvertible",
            "Comparable",
            "Hashable",
            "Equatable",
        ],
        "Array" | "ContiguousArray" | "ArraySlice" => &[
            "RandomAccessCollection",
            "BidirectionalCollection",
            "MutableCollection",
            "RangeReplaceableCollection",
            "Collection",
            "Sequence",
        ],
        "Set" => &[
            "SetAlgebra",
            "Collection",
            "Sequence",
            "Hashable",
            "Equatable",
        ],
        "Dictionary" | "Slice" => &["Collection", "Sequence"],
        "Data" => &[
            "RandomAccessCollection",
            "BidirectionalCollection",
            "MutableCollection",
            "RangeReplaceableCollection",
            "Collection",
            "Sequence",
            "ContiguousBytes",
            "DataProtocol",
            "MutableDataProtocol",
        ],
        "Range" | "ClosedRange" | "UnsafeBufferPointer" | "UnsafeRawBufferPointer" => &[
            "RandomAccessCollection",
            "BidirectionalCollection",
            "Collection",
            "Sequence",
        ],
        "UnsafeMutableBufferPointer" | "UnsafeMutableRawBufferPointer" => &[
            "RandomAccessCollection",
            "BidirectionalCollection",
            "MutableCollection",
            "Collection",
            "Sequence",
        ],
        "Int" | "Int8" | "Int16" | "Int32" | "Int64" => &[
            "FixedWidthInteger",
            "SignedInteger",
            "BinaryInteger",
            "SignedNumeric",
            "Numeric",
            "AdditiveArithmetic",
            "Strideable",
            "Comparable",
            "Hashable",
            "Equatable",
        ],
        "UInt" | "UInt8" | "UInt16" | "UInt32" | "UInt64" => &[
            "FixedWidthInteger",
            "UnsignedInteger",
            "BinaryInteger",
            "Numeric",
            "AdditiveArithmetic",
            "Strideable",
            "Comparable",
            "Hashable",
            "Equatable",
        ],
        "Double" | "Float" | "Float80" | "CGFloat" => &[
            "BinaryFloatingPoint",
            "FloatingPoint",
            "SignedNumeric",
            "Numeric",
            "AdditiveArithmetic",
            "Strideable",
            "Comparable",
            "Hashable",
            "Equatable",
        ],
        other => protocol_supertypes(other),
    }
}

/// Standard-library protocol refinements for [`supertypes`].
fn protocol_supertypes(proto: &str) -> &'static [&'static str] {
    match proto {
        "StringProtocol" => &[
            "BidirectionalCollection",
            "Collection",
            "Sequence",
            "RangeReplaceableCollection",
        ],
        "RandomAccessCollection" => &["BidirectionalCollection", "Collection", "Sequence"],
        "BidirectionalCollection" | "MutableCollection" | "RangeReplaceableCollection" => {
            &["Collection", "Sequence"]
        }
        "Collection" => &["Sequence"],
        "FixedWidthInteger" | "SignedInteger" | "UnsignedInteger" => &[
            "BinaryInteger",
            "Numeric",
            "AdditiveArithmetic",
            "Comparable",
            "Hashable",
            "Equatable",
        ],
        "BinaryInteger" => &[
            "Numeric",
            "AdditiveArithmetic",
            "Comparable",
            "Hashable",
            "Equatable",
        ],
        "BinaryFloatingPoint" | "FloatingPoint" => &[
            "SignedNumeric",
            "Numeric",
            "AdditiveArithmetic",
            "Comparable",
            "Hashable",
            "Equatable",
        ],
        "OptionSet" => &["SetAlgebra", "RawRepresentable", "Equatable"],
        "SetAlgebra" | "Hashable" | "Comparable" => &["Equatable"],
        "Codable" => &["Encodable", "Decodable"],
        _ => &[],
    }
}

/// Returns `true` if `name` is a primitive scalar or string type whose standard operators
/// (`==`, `<`, `+`, `-`, ...) are builtins rather than workspace overloads.
pub(crate) fn is_primitive_scalar(name: &str) -> bool {
    matches!(
        name,
        "Int"
            | "Int8"
            | "Int16"
            | "Int32"
            | "Int64"
            | "UInt"
            | "UInt8"
            | "UInt16"
            | "UInt32"
            | "UInt64"
            | "Double"
            | "Float"
            | "Float80"
            | "CGFloat"
            | "Bool"
            | "Character"
            | "String"
            | "Substring"
            | "StaticString"
    )
}

/// Swift standard library types and protocols.
fn is_core_type(name: &str) -> bool {
    matches!(
        name,
        "Int"
            | "Int8"
            | "Int16"
            | "Int32"
            | "Int64"
            | "UInt"
            | "UInt8"
            | "UInt16"
            | "UInt32"
            | "UInt64"
            | "Double"
            | "Float"
            | "Float80"
            | "Bool"
            | "Character"
            | "String"
            | "Substring"
            | "StaticString"
            | "Unicode"
            | "Array"
            | "ArraySlice"
            | "Slice"
            | "ContiguousArray"
            | "Set"
            | "Dictionary"
            | "Optional"
            | "Result"
            | "Range"
            | "ClosedRange"
            | "Sequence"
            | "Collection"
            | "Error"
            | "Never"
            | "Void"
            | "Any"
            | "AnyObject"
            | "AnyHashable"
            | "AnyIterator"
            | "AnySequence"
            | "AnyCollection"
            | "KeyPath"
            | "Hasher"
            | "Mirror"
            | "ObjectIdentifier"
            | "MemoryLayout"
            | "CommandLine"
            | "Task"
            | "TaskGroup"
            | "ThrowingTaskGroup"
            | "MainActor"
            | "AsyncStream"
            | "AsyncThrowingStream"
            | "CheckedContinuation"
            | "UnsafeContinuation"
            | "Regex"
            | "UnsafePointer"
            | "UnsafeMutablePointer"
            | "UnsafeRawPointer"
            | "UnsafeMutableRawPointer"
            | "UnsafeBufferPointer"
            | "UnsafeMutableBufferPointer"
            | "UnsafeRawBufferPointer"
            | "UnsafeMutableRawBufferPointer"
            | "Span"
            | "MutableSpan"
            | "OutputSpan"
            | "OpaquePointer"
            | "Codable"
            | "Encodable"
            | "Decodable"
            | "Encoder"
            | "Decoder"
            | "CodingKey"
            | "KeyedEncodingContainer"
            | "KeyedDecodingContainer"
            | "UnkeyedEncodingContainer"
            | "UnkeyedDecodingContainer"
            | "SingleValueEncodingContainer"
            | "SingleValueDecodingContainer"
            | "DecodingError"
            | "EncodingError"
            | "CodingUserInfoKey"
            | "Equatable"
            | "Hashable"
            | "Comparable"
            | "CaseIterable"
            | "RawRepresentable"
            | "CustomStringConvertible"
            | "CustomDebugStringConvertible"
            | "Sendable"
    )
}

/// Returns `true` for standard library protocols that are commonly extended.
fn is_core_protocol(name: &str) -> bool {
    matches!(
        name,
        "BidirectionalCollection"
            | "RandomAccessCollection"
            | "MutableCollection"
            | "RangeReplaceableCollection"
            | "StringProtocol"
            | "LosslessStringConvertible"
            | "TextOutputStream"
            | "TextOutputStreamable"
            | "IteratorProtocol"
            | "Identifiable"
            | "OptionSet"
            | "SetAlgebra"
            | "Numeric"
            | "BinaryInteger"
            | "FixedWidthInteger"
            | "SignedInteger"
            | "UnsignedInteger"
            | "SignedNumeric"
            | "FloatingPoint"
            | "BinaryFloatingPoint"
            | "Strideable"
            | "ExpressibleByStringLiteral"
            | "ExpressibleByIntegerLiteral"
            | "ExpressibleByArrayLiteral"
            | "ExpressibleByDictionaryLiteral"
            | "ExpressibleByBooleanLiteral"
            | "ExpressibleByNilLiteral"
            | "ExpressibleByFloatLiteral"
            | "ExpressibleByExtendedGraphemeClusterLiteral"
            | "ExpressibleByUnicodeScalarLiteral"
            | "ExpressibleByStringInterpolation"
            | "CustomReflectable"
            | "AsyncSequence"
            | "AsyncIteratorProtocol"
            | "Actor"
    )
}

/// Foundation and Dispatch types.
fn is_foundation_type(name: &str) -> bool {
    is_foundation_ns_type(name)
        || matches!(
            name,
            "Data"
                | "Date"
                | "DateInterval"
                | "Measurement"
                | "Decimal"
                | "URL"
                | "URLSession"
                | "URLRequest"
                | "URLComponents"
                | "URLQueryItem"
                | "URLResponse"
                | "HTTPURLResponse"
                | "URLSessionTask"
                | "URLSessionDataTask"
                | "URLSessionDownloadTask"
                | "URLSessionUploadTask"
                | "URLSessionWebSocketTask"
                | "URLSessionStreamTask"
                | "URLSessionConfiguration"
                | "URLSessionTaskMetrics"
                | "URLAuthenticationChallenge"
                | "URLCredential"
                | "URLProtectionSpace"
                | "URLCache"
                | "HTTPCookie"
                | "HTTPCookieStorage"
                | "CachedURLResponse"
                | "URLError"
                | "InputStream"
                | "OutputStream"
                | "Operation"
                | "OperationQueue"
                | "Progress"
                | "UUID"
                | "FileManager"
                | "FileHandle"
                | "Process"
                | "ProcessInfo"
                | "Pipe"
                | "Thread"
                | "CharacterSet"
                | "IndexSet"
                | "Locale"
                | "Calendar"
                | "DateComponents"
                | "TimeZone"
                | "TimeInterval"
                | "Scanner"
                | "Bundle"
                | "RunLoop"
                | "Timer"
                | "UserDefaults"
                | "Notification"
                | "NotificationCenter"
                | "JSONEncoder"
                | "JSONDecoder"
                | "JSONSerialization"
                | "PropertyListEncoder"
                | "PropertyListDecoder"
                | "DateFormatter"
                | "ISO8601DateFormatter"
                | "NumberFormatter"
                | "DispatchQueue"
                | "DispatchGroup"
                | "DispatchSemaphore"
                | "DispatchTime"
                | "DispatchWorkItem"
                | "CocoaError"
                | "POSIXError"
                | "LocalizedError"
        )
}

/// Objective-C bridged `NS*` Foundation types.
fn is_foundation_ns_type(name: &str) -> bool {
    matches!(
        name,
        "NSNumber"
            | "NSData"
            | "NSURL"
            | "NSURLRequest"
            | "NSMutableURLRequest"
            | "NSLock"
            | "NSRecursiveLock"
            | "NSString"
            | "NSError"
            | "NSObject"
            | "NSRegularExpression"
            | "NSRange"
            | "NSAttributedString"
            | "NSMutableAttributedString"
            | "NSNotification"
            | "NSDate"
            | "NSBundle"
            | "NSLocale"
            | "NSCalendar"
            | "NSTimeZone"
            | "NSUUID"
            | "NSIndexSet"
            | "NSCharacterSet"
            | "NSValue"
            | "NSNull"
            | "NSArray"
            | "NSDictionary"
            | "NSSet"
            | "NSMutableData"
            | "NSMutableString"
            | "NSMutableArray"
            | "NSMutableDictionary"
            | "NSMutableSet"
    )
}

/// Apple platform SDK types (`Security`, `UIKit`, `AppKit`, `CoreGraphics`, `CoreImage`,
/// `PhotosUI`, `WatchKit`, `TVUIKit`, `CarPlay`) that libraries commonly extend.
fn is_platform_sdk_type(name: &str) -> bool {
    matches!(
        name,
        "SecTrust"
            | "SecCertificate"
            | "SecPolicy"
            | "SecKey"
            | "SecIdentity"
            | "NSImage"
            | "UIImage"
            | "NSView"
            | "UIView"
            | "NSColor"
            | "UIColor"
            | "NSImageView"
            | "UIImageView"
            | "NSButton"
            | "UIButton"
            | "NSTextAttachment"
            | "NSComboButton"
            | "NSColorWell"
            | "NSTableViewRowAction"
            | "NSMenuItem"
            | "NSPathControlItem"
            | "NSToolbarItem"
            | "CGImage"
            | "CIImage"
            | "CGSize"
            | "CGRect"
            | "CGPoint"
            | "CGFloat"
            | "CGColor"
            | "CGContext"
            | "PHLivePhotoView"
            | "WKInterfaceImage"
            | "TVMonogramView"
            | "CPListItem"
            | "UIApplication"
            | "NSApplication"
            | "UIScreen"
            | "NSScreen"
            | "UIWindow"
            | "NSWindow"
            | "UIViewController"
            | "NSViewController"
            | "UIBezierPath"
            | "NSBezierPath"
            | "CALayer"
            | "CAAnimation"
            | "CADisplayLink"
            | "CGPath"
            | "CGAffineTransform"
            | "CGVector"
            | "CGColorSpace"
            | "CGImageSource"
            | "CGImageDestination"
            | "CIContext"
            | "CIFilter"
            | "NSBitmapImageRep"
            | "NSGraphicsContext"
            | "UIGraphicsImageRenderer"
            | "UICollectionView"
            | "UITableView"
            | "UILabel"
            | "UITextView"
            | "UITextField"
            | "UIControl"
            | "UIScrollView"
            | "UINavigationController"
            | "UITabBarController"
            | "UITraitCollection"
            | "UIEdgeInsets"
            | "NSEdgeInsets"
            | "NSDirectionalEdgeInsets"
            | "UIFont"
            | "NSFont"
            | "UIAlertController"
            | "UIActivityIndicatorView"
            | "NSProgressIndicator"
    )
}

/// Returns `true` if `type_name.member` is a standard Apple SDK singleton static property
/// whose type is `type_name` (e.g. `NotificationCenter.default`, `FileManager.default`).
pub(crate) fn is_sdk_singleton(type_name: &str, member: &str) -> bool {
    matches!(
        (type_name, member),
        ("NotificationCenter" | "FileManager", "default")
            | (
                "URLSession"
                    | "URLCache"
                    | "HTTPCookieStorage"
                    | "MainActor"
                    | "UIApplication"
                    | "NSApplication",
                "shared"
            )
            | (
                "DispatchQueue" | "OperationQueue" | "RunLoop" | "Bundle" | "UIScreen" | "NSScreen",
                "main"
            )
            | ("UserDefaults", "standard")
            | ("ProcessInfo", "processInfo")
            | (
                "OperationQueue" | "RunLoop" | "Calendar" | "Locale" | "TimeZone",
                "current"
            )
    )
}

/// Returns the standard Apple SDK property type for well-known `CoreGraphics` / `UIKit` / `AppKit`
/// geometry properties (`CGPoint.x` -> `CGFloat`, `UIView.bounds` -> `CGRect`, ...).
pub(crate) fn sdk_property_type(type_name: &str, member: &str) -> Option<&'static str> {
    match (type_name, member) {
        ("CGPoint", "x" | "y")
        | ("CGSize", "width" | "height")
        | ("CGRect", "width" | "height" | "minX" | "maxX" | "minY" | "maxY" | "midX" | "midY") => {
            Some("CGFloat")
        }
        ("CGRect", "origin") => Some("CGPoint"),
        ("CGRect", "size") => Some("CGSize"),
        ("UIView" | "NSView" | "UIImageView" | "NSImageView" | "CALayer", "bounds" | "frame") => {
            Some("CGRect")
        }
        _ => None,
    }
}

/// `XCTest` assertion functions and types.
fn is_xctest_name(name: &str) -> bool {
    name.starts_with("XCT")
}
