#include "parser.h"

namespace acmecore {

PacketParser::PacketParser(uint16_t expected_protocol)
    : expected_protocol_(expected_protocol) {}

bool PacketParser::validate_header(const std::vector<uint8_t>& bytes) const {
    if (bytes.size() < 12) {
        return false;
    }
    uint16_t proto = static_cast<uint16_t>((bytes[0] << 8) | bytes[1]);
    if (proto != expected_protocol_) {
        return false;
    }
    uint16_t flags = static_cast<uint16_t>((bytes[2] << 8) | bytes[3]);
    return (flags & 0x8000u) == 0;
}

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

uint32_t PacketParser::read_u32_be(const std::vector<uint8_t>& bytes, size_t offset) const {
    if (offset + 4 > bytes.size()) {
        return 0;
    }
    return (static_cast<uint32_t>(bytes[offset]) << 24) |
           (static_cast<uint32_t>(bytes[offset + 1]) << 16) |
           (static_cast<uint32_t>(bytes[offset + 2]) << 8) |
           static_cast<uint32_t>(bytes[offset + 3]);
}

}  // namespace acmecore
