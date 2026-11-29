#include "parser.h"

namespace acmecore {

ParsedPacket PacketParser::parse(const std::vector<uint8_t>& bytes) const {
    ParsedPacket result;
    if (!validate_header(bytes)) {
        return result;
    }
    result.kind = static_cast<uint16_t>((bytes[4] << 8) | bytes[5]);
    result.sequence = static_cast<uint16_t>((bytes[6] << 8) | bytes[7]);
    result.amount_cents = read_u32_be(bytes, 8);
    if (result.kind == 0 || result.amount_cents == 0) {
        return result;
    }
    result.account_tag = decode_payload(bytes, 12);
    if (result.account_tag.empty()) {
        return result;
    }
    result.valid = true;
    return result;
}

BatchParseStats PacketParser::parse_batch(const std::vector<std::vector<uint8_t>>& frames) const {
    BatchParseStats stats;
    stats.total_frames = frames.size();
    for (const auto& frame : frames) {
        ParsedPacket parsed = parse(frame);
        if (parsed.valid) {
            stats.valid_frames += 1;
            stats.total_amount_cents += parsed.amount_cents;
        }
    }
    return stats;
}

std::string PacketParser::decode_payload(const std::vector<uint8_t>& bytes, size_t offset) const {
    if (offset >= bytes.size()) {
        return "";
    }
    std::string out;
    out.reserve(bytes.size() - offset);
    for (size_t i = offset; i < bytes.size(); ++i) {
        uint8_t ch = bytes[i];
        if (ch == 0) {
            break;
        }
        if (ch >= 32 && ch <= 126) {
            out.push_back(static_cast<char>(ch));
        }
    }
    return out;
}

}  // namespace acmecore
