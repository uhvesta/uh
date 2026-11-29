#ifndef ACMECORE_CHECKSUM_H
#define ACMECORE_CHECKSUM_H

#include <stddef.h>
#include <stdint.h>

#define ACME_FRAME_MAGIC 0xAC4E
#define ACME_FRAME_VERSION_1 1

typedef struct acme_frame {
    uint16_t magic;
    uint8_t version;
    uint8_t flags;
    const uint8_t *payload;
    size_t payload_len;
    uint16_t crc16;
} acme_frame_t;

uint16_t acme_crc16(const uint8_t *data, size_t len);
int acme_verify_frame(const acme_frame_t *frame);
void acme_seal_frame(acme_frame_t *frame);

#endif
