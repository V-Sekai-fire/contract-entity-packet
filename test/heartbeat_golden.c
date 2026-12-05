/*
 * The emitted C heartbeat codec, against the Lean spec's own bytes.
 *
 * Each row of heartbeat_golden.csv is the hex Lean encoded and the five fields it encoded. The C
 * must encode the fields to that hex and decode the hex to those fields. It must also refuse the
 * same bytes as soon as they are not a heartbeat: another class byte, another command type, one
 * byte short.
 *
 *   cc -std=c11 -I build test/heartbeat_golden.c -o build/heartbeat_golden
 *   ./build/heartbeat_golden build/heartbeat_golden.csv
 *
 * SPDX-License-Identifier: MIT
 */

#include "entity_heartbeat.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void hex_of(const uint8_t *b, char *out)
{
	static const char digits[] = "0123456789abcdef";

	for (int i = 0; i < XR_PACKET_SIZE; i++) {
		out[i * 2] = digits[b[i] >> 4];
		out[i * 2 + 1] = digits[b[i] & 15];
	}
	out[XR_PACKET_SIZE * 2] = '\0';
}

static int unhex(const char *text, uint8_t *out)
{
	if (strlen(text) != XR_PACKET_SIZE * 2)
		return 0;
	for (int i = 0; i < XR_PACKET_SIZE; i++) {
		unsigned int byte = 0;
		if (sscanf(text + i * 2, "%2x", &byte) != 1)
			return 0;
		out[i] = (uint8_t)byte;
	}
	return 1;
}

static int same(const xr_island_heartbeat_t *a, const xr_island_heartbeat_t *b)
{
	return a->zone == b->zone && a->owner == b->owner && a->epoch == b->epoch && a->tick == b->tick &&
	       a->durable_tick == b->durable_tick;
}

/* The row's problem, or NULL when the C agrees with it. */
static const char *row_error(const char *hex, const xr_island_heartbeat_t *fields)
{
	uint8_t wire[XR_PACKET_SIZE];
	char got[XR_PACKET_SIZE * 2 + 1];
	xr_island_heartbeat_t decoded;

	xr_island_heartbeat_encode(fields, wire);
	hex_of(wire, got);
	if (strcmp(got, hex) != 0)
		return "the fields encode to other bytes";
	if (!unhex(hex, wire))
		return "the hex is not 100 bytes of lowercase hexadecimal";
	if (!xr_island_heartbeat_decode(wire, XR_PACKET_SIZE, &decoded))
		return "the hex is refused";
	if (!same(&decoded, fields))
		return "the hex decodes to other fields";
	if (xr_island_heartbeat_decode(wire, XR_PACKET_SIZE - 1, &decoded))
		return "the hex one byte short is read";

	wire[XR_PACKET_OFF_CLASS_OWNER + 3] = XR_PACKET_CLASS_PROP;
	if (xr_island_heartbeat_decode(wire, XR_PACKET_SIZE, &decoded))
		return "the hex as a prop is read";
	wire[XR_PACKET_OFF_CLASS_OWNER + 3] = XR_PACKET_CLASS_COMMAND;
	wire[XR_PACKET_OFF_SUB_INDEX] = XR_COMMAND_ISLAND_HEARTBEAT + 1;
	if (xr_island_heartbeat_decode(wire, XR_PACKET_SIZE, &decoded))
		return "the hex as another command type is read";
	return NULL;
}

int main(int argc, char **argv)
{
	const char *path = argc > 1 ? argv[1] : "build/heartbeat_golden.csv";
	FILE *file = fopen(path, "r");
	char line[512];
	int rows = 0, bad = 0;

	if (!file) {
		fprintf(stderr, "cannot read %s -- run `lake exe packet_emit` first\n", path);
		return 2;
	}
	if (!fgets(line, sizeof line, file)) { /* the header row */
		fprintf(stderr, "%s is empty\n", path);
		fclose(file);
		return 2;
	}
	while (fgets(line, sizeof line, file)) {
		char hex[XR_PACKET_SIZE * 2 + 1];
		unsigned long long zone, owner, epoch, tick, durable_tick;
		xr_island_heartbeat_t fields;
		const char *error;

		if (sscanf(line, "%200[0-9a-f],%llu,%llu,%llu,%llu,%llu", hex, &zone, &owner, &epoch, &tick,
		           &durable_tick) != 6) {
			fprintf(stderr, "row %d is not hex and five numbers\n", rows + 1);
			bad++;
			rows++;
			continue;
		}
		fields.zone = (uint32_t)zone;
		fields.owner = owner;
		fields.epoch = epoch;
		fields.tick = tick;
		fields.durable_tick = durable_tick;
		error = row_error(hex, &fields);
		if (error) {
			fprintf(stderr, "row %d: %s\n", rows + 1, error);
			bad++;
		}
		rows++;
	}
	fclose(file);

	/* A run that read no rows passes every comparison it made. */
	if (rows == 0) {
		fprintf(stderr, "%s held no rows\n", path);
		return 2;
	}
	if (bad) {
		fprintf(stderr, "HEARTBEAT DIFFERENTIAL FAIL: %d of %d rows\n", bad, rows);
		return 1;
	}
	printf("HEARTBEAT DIFFERENTIAL PASS: %d of %d rows match the Lean bytes\n", rows, rows);
	return 0;
}
