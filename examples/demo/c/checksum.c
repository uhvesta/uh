#include "checksum.h"

uint16_t acme_crc16(const uint8_t *data, size_t len) {
    uint16_t crc = 0xFFFF;
    if (data == NULL) {
        return crc;
    }
    for (size_t i = 0; i < len; ++i) {
        crc ^= (uint16_t)data[i] << 8;
        for (int bit = 0; bit < 8; ++bit) {
            if ((crc & 0x8000) != 0) {
                crc = (uint16_t)((crc << 1) ^ 0x1021);
            } else {
                crc <<= 1;
            }
        }
    }
    return crc;
}

int acme_verify_frame(const acme_frame_t *frame) {
    if (frame == NULL) {
        return -1;
    }
    if (frame->magic != ACME_FRAME_MAGIC) {
        return -2;
    }
    uint16_t expected = acme_crc16(frame->payload, frame->payload_len);
    if (expected != frame->crc16) {
        return -3;
    }
    return 0;
}

void acme_seal_frame(acme_frame_t *frame) {
    if (frame == NULL) {
        return;
    }
    frame->magic = ACME_FRAME_MAGIC;
    frame->version = ACME_FRAME_VERSION_1;
    frame->crc16 = acme_crc16(frame->payload, frame->payload_len);
}
