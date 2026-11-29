#ifndef ACMECORE_PARSER_H
#define ACMECORE_PARSER_H

#include <cstdint>
#include <string>
#include <vector>

namespace acmecore {

struct ParsedPacket {
    uint16_t kind = 0;
    uint16_t sequence = 0;
    uint32_t amount_cents = 0;
    std::string account_tag;
    bool valid = false;
};

class PacketParser {
  public:
    explicit PacketParser(uint16_t expected_protocol);

    bool validate_header(const std::vector<uint8_t>& bytes) const;
    ParsedPacket parse(const std::vector<uint8_t>& bytes) const;
    std::string decode_payload(const std::vector<uint8_t>& bytes, size_t offset) const;

  private:
    uint16_t expected_protocol_;
    uint32_t read_u32_be(const std::vector<uint8_t>& bytes, size_t offset) const;
};

}  // namespace acmecore

#endif
