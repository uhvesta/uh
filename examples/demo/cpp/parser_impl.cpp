#include "parser.h"

namespace acmecore {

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
