/*
 * The emitted C prop payload codec, against the Lean spec's own bytes.
 *
 * Each row of prop_payload_golden.csv is a whole prop packet as Lean encoded it, with the angular
 * velocity codes and the tick in its payload. The C must read those numbers from the packet, and
 * writing them over a payload of other bytes must give the same hundred bytes. The reserved bytes
 * must not change what it reads. It must also refuse the same bytes as soon as they are not a
 * prop: another class byte, one byte short.
 *
 *   cc -std=c11 -I build test/prop_payload_golden.c -o build/prop_payload_golden
 *   ./build/prop_payload_golden build/prop_payload_golden.csv
 *
 * SPDX-License-Identifier: MIT
 */

#include "entity_prop_payload.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

static int same(const xr_prop_payload_t *a, const xr_prop_payload_t *b)
{
	return a->ang_vel[0] == b->ang_vel[0] && a->ang_vel[1] == b->ang_vel[1] && a->ang_vel[2] == b->ang_vel[2] &&
	       a->tick == b->tick;
}

/* The row's problem, or NULL when the C agrees with it. */
static const char *row_error(const char *hex, const xr_prop_payload_t *fields)
{
	uint8_t wire[XR_PACKET_SIZE];
	uint8_t written[XR_PACKET_SIZE];
	xr_prop_payload_t read;

	if (!unhex(hex, wire))
		return "the hex is not 100 bytes of lowercase hexadecimal";
	if (!xr_prop_payload_read(wire, XR_PACKET_SIZE, &read))
		return "the packet is refused";
	if (!same(&read, fields))
		return "the packet reads as other numbers";
	if (xr_prop_payload_read(wire, XR_PACKET_SIZE - 1, &read))
		return "the packet one byte short is read";

	memcpy(written, wire, sizeof written);
	memset(written + XR_PROP_OFF_RESERVED, 0xff, XR_PROP_RESERVED_LEN);
	if (!xr_prop_payload_read(written, XR_PACKET_SIZE, &read) || !same(&read, fields))
		return "the packet with its reserved bytes set is refused or reads as other numbers";

	memcpy(written, wire, sizeof written);
	memset(written + XR_PACKET_PAYLOAD_OFFSET, 0xff, XR_PACKET_PAYLOAD_LEN);
	xr_prop_payload_write(fields, written);
	if (memcmp(written, wire, sizeof written) != 0)
		return "the numbers write other bytes";

	wire[XR_PACKET_OFF_CLASS_OWNER + 3] = XR_PACKET_CLASS_COMMAND;
	if (xr_prop_payload_read(wire, XR_PACKET_SIZE, &read))
		return "the packet as a command is read";
	wire[XR_PACKET_OFF_CLASS_OWNER + 3] = XR_PACKET_CLASS_AVATAR;
	if (xr_prop_payload_read(wire, XR_PACKET_SIZE, &read))
		return "the packet as an avatar is read";
	return NULL;
}

int main(int argc, char **argv)
{
	const char *path = argc > 1 ? argv[1] : "build/prop_payload_golden.csv";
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
		int x, y, z;
		unsigned long long tick;
		xr_prop_payload_t fields;
		const char *error;

		if (sscanf(line, "%200[0-9a-f],%d,%d,%d,%llu", hex, &x, &y, &z, &tick) != 5) {
			fprintf(stderr, "row %d is not hex and four numbers\n", rows + 1);
			bad++;
			rows++;
			continue;
		}
		fields.ang_vel[0] = (int16_t)x;
		fields.ang_vel[1] = (int16_t)y;
		fields.ang_vel[2] = (int16_t)z;
		fields.tick = tick;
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
		fprintf(stderr, "PROP PAYLOAD DIFFERENTIAL FAIL: %d of %d rows\n", bad, rows);
		return 1;
	}
	printf("PROP PAYLOAD DIFFERENTIAL PASS: %d of %d rows match the Lean bytes\n", rows, rows);
	return 0;
}
