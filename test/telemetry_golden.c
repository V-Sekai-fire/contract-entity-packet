/*
 * The emitted C telemetry codec, against the Lean spec's own bytes.
 *
 * telemetry_golden.csv: each row is the hex Lean encoded, the record as text, and the UTF-8 of the
 * message a log hashed. The C must decode the hex to that text, encode it back to the hex, and hash
 * the message to the record's hash. It must refuse the same bytes truncated, one byte long, under an
 * unknown kind, under the heartbeat's sub_index, and with a nonzero byte in gid, hlc or the reserved
 * tail; and every single-byte change must be refused or decode to a record that encodes to exactly
 * the changed bytes. Every heartbeat in heartbeat_golden.csv must be refused. The registry and the
 * derive vectors are held to telemetry_registry.csv and telemetry_derive_golden.csv.
 *
 *   cc -std=c11 -I build test/telemetry_golden.c -o build/telemetry_golden
 *   ./build/telemetry_golden build/telemetry_golden.csv build/telemetry_registry.csv \
 *       build/telemetry_derive_golden.csv build/heartbeat_golden.csv
 *
 * SPDX-License-Identifier: MIT
 */

#include "entity_telemetry.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define LINE_CAPACITY 4096

static int unhex_bytes(const char *text, size_t length, uint8_t *out, size_t capacity)
{
	if (length % 2 || length / 2 > capacity)
		return -1;
	for (size_t i = 0; i < length / 2; i++) {
		unsigned int byte = 0;
		if (sscanf(text + i * 2, "%2x", &byte) != 1)
			return -1;
		out[i] = (uint8_t)byte;
	}
	return (int)(length / 2);
}

static void hex_of(const uint8_t *b, char *out)
{
	static const char digits[] = "0123456789abcdef";
	for (int i = 0; i < XR_PACKET_SIZE; i++) {
		out[i * 2] = digits[b[i] >> 4];
		out[i * 2 + 1] = digits[b[i] & 15];
	}
	out[XR_PACKET_SIZE * 2] = '\0';
}

static void text_of(const xr_telemetry_t *t, char *out, size_t capacity)
{
	int at = 0;
	switch (t->kind) {
		case XR_TELEMETRY_KIND_GAUGE:
			at = snprintf(out, capacity, "gauge session=%llu build=%u minute=%u metrics=", (unsigned long long)t->session,
			              (unsigned)t->build, (unsigned)t->minute_index);
			for (int i = 0; i < t->metric_count; i++)
				at += snprintf(out + at, capacity - at, "%s%u:%u", i ? ";" : "", (unsigned)t->metrics[i].id,
				               (unsigned)t->metrics[i].value);
			break;
		case XR_TELEMETRY_KIND_SPAN:
			at = snprintf(out, capacity, "span session=%llu build=%u name=%u start=%u duration=%u status=%u attributes=",
			              (unsigned long long)t->session, (unsigned)t->build, (unsigned)t->span_name,
			              (unsigned)t->start_offset_minutes, (unsigned)t->duration_minutes, (unsigned)t->status);
			for (int i = 0; i < t->attribute_count; i++)
				at += snprintf(out + at, capacity - at, "%s%u:%u", i ? ";" : "", (unsigned)t->attributes[i].id,
				               (unsigned)t->attributes[i].value);
			break;
		case XR_TELEMETRY_KIND_LOG:
			snprintf(out, capacity,
			         "log session=%llu build=%u severity=%u event=%u file=%u line=%u column=%u hash=%u occurrences=%u",
			         (unsigned long long)t->session, (unsigned)t->build, (unsigned)t->severity, (unsigned)t->event_name,
			         (unsigned)t->code_file, (unsigned)t->line, (unsigned)t->column, (unsigned)t->message_hash,
			         (unsigned)t->occurrences);
			break;
		default:
			snprintf(out, capacity, "kind %u", (unsigned)t->kind);
	}
}

static int refused(const uint8_t *wire, size_t count)
{
	xr_telemetry_t t;
	return !xr_telemetry_decode(wire, count, &t);
}

/* The row's problem, or NULL when the C agrees with it. */
static const char *row_error(const char *hex, const char *record, const char *message_hex)
{
	uint8_t wire[XR_PACKET_SIZE + 1] = {0};
	uint8_t changed[XR_PACKET_SIZE];
	uint8_t again[XR_PACKET_SIZE];
	uint8_t message[512];
	char got[XR_PACKET_SIZE * 2 + 1];
	char text[LINE_CAPACITY];
	xr_telemetry_t decoded;
	static const uint8_t unknown_kinds[] = {0, 4, 255};
	static const uint8_t outside_fields[] = {0, 3, 40, 47, 98, 99};
	static const uint8_t deltas[] = {1, 0x80, 0xFF};

	if (unhex_bytes(hex, strlen(hex), wire, XR_PACKET_SIZE) != XR_PACKET_SIZE)
		return "the hex is not 100 bytes of lowercase hexadecimal";
	if (!xr_telemetry_decode(wire, XR_PACKET_SIZE, &decoded))
		return "the hex is refused";
	text_of(&decoded, text, sizeof text);
	if (strcmp(text, record) != 0)
		return "the hex decodes to another record";
	if (!xr_telemetry_encode(&decoded, again))
		return "the decoded record does not encode";
	hex_of(again, got);
	if (strcmp(got, hex) != 0)
		return "the record encodes to other bytes";
	if (*message_hex) {
		int length = unhex_bytes(message_hex, strlen(message_hex), message, sizeof message);
		if (length < 0)
			return "the message is not hexadecimal";
		if (xr_telemetry_message_hash(message, (size_t)length) != decoded.message_hash)
			return "the message hashes to another value";
	}

	if (!refused(wire, XR_PACKET_SIZE - 1))
		return "the hex truncated is read";
	if (!refused(wire, XR_PACKET_SIZE + 1))
		return "the hex one byte long is read";
	for (size_t i = 0; i < sizeof unknown_kinds; i++) {
		memcpy(changed, wire, XR_PACKET_SIZE);
		changed[XR_TELEMETRY_OFF_KIND] = unknown_kinds[i];
		if (!refused(changed, XR_PACKET_SIZE))
			return "the hex under an unknown kind is read";
	}
	memcpy(changed, wire, XR_PACKET_SIZE);
	xr__pu32(changed + XR_PACKET_OFF_SUB_INDEX, 0x00240001u);
	if (!refused(changed, XR_PACKET_SIZE))
		return "the hex under the heartbeat's sub_index is read";
	for (size_t i = 0; i < sizeof outside_fields; i++) {
		memcpy(changed, wire, XR_PACKET_SIZE);
		changed[outside_fields[i]] = 1;
		if (!refused(changed, XR_PACKET_SIZE))
			return "the hex with a nonzero padding byte is read";
	}
	for (int index = 0; index < XR_PACKET_SIZE; index++) {
		for (size_t d = 0; d < sizeof deltas; d++) {
			memcpy(changed, wire, XR_PACKET_SIZE);
			changed[index] ^= deltas[d];
			if (!xr_telemetry_decode(changed, XR_PACKET_SIZE, &decoded))
				continue;
			if (!xr_telemetry_encode(&decoded, again) || memcmp(again, changed, XR_PACKET_SIZE) != 0)
				return "a changed byte rides along in a record that encodes to other bytes";
		}
	}
	return NULL;
}

/* Splits `line` at its first `fields - 1` commas, in place; the last field keeps the rest. */
static int split(char *line, char **out, int fields)
{
	int count = 0;
	line[strcspn(line, "\r\n")] = '\0';
	out[count++] = line;
	for (char *at = line; *at && count < fields; at++) {
		if (*at == ',') {
			*at = '\0';
			out[count++] = at + 1;
		}
	}
	return count;
}

static FILE *open_with_header(const char *path, char *line)
{
	FILE *file = fopen(path, "r");
	if (!file) {
		fprintf(stderr, "cannot read %s -- run `lake exe packet_emit` first\n", path);
		return NULL;
	}
	if (!fgets(line, LINE_CAPACITY, file)) {
		fprintf(stderr, "%s is empty\n", path);
		fclose(file);
		return NULL;
	}
	return file;
}

static const char *value_type_name(uint8_t value_type)
{
	switch (value_type) {
		case XR_TELEMETRY_VALUE_NONE: return "none";
		case XR_TELEMETRY_VALUE_INTEGER: return "integer";
		case XR_TELEMETRY_VALUE_BOOLEAN: return "boolean";
		case XR_TELEMETRY_VALUE_ENUMERATION: return "enumeration";
		default: return "?";
	}
}

static const char *entry_kind_name(uint8_t kind)
{
	switch (kind) {
		case XR_TELEMETRY_ENTRY_GAUGE: return "gauge";
		case XR_TELEMETRY_ENTRY_SPAN: return "span";
		case XR_TELEMETRY_ENTRY_SPAN_ATTRIBUTE: return "span_attribute";
		case XR_TELEMETRY_ENTRY_LOG_EVENT: return "log_event";
		case XR_TELEMETRY_ENTRY_CODE_FILE: return "code_file";
		default: return "?";
	}
}

static int check_registry(const char *path)
{
	char line[LINE_CAPACITY];
	FILE *file = open_with_header(path, line);
	int rows = 0, bad = 0;
	if (!file)
		return -1;
	while (fgets(line, sizeof line, file)) {
		char *cells[6];
		char values[LINE_CAPACITY] = "";
		const xr_telemetry_entry_t *entry = rows < XR_TELEMETRY_REGISTRY_COUNT ? &xr_telemetry_registry[rows] : NULL;
		if (split(line, cells, 6) != 6 || !entry) {
			bad++;
			rows++;
			continue;
		}
		for (int i = 0; i < entry->value_count; i++) {
			if (i)
				strcat(values, "|");
			strcat(values, entry->value_names[i]);
		}
		if ((unsigned)atoi(cells[0]) != entry->id || strcmp(cells[1], entry_kind_name(entry->kind)) ||
		    strcmp(cells[2], entry->name) || strcmp(cells[3], entry->unit) ||
		    strcmp(cells[4], value_type_name(entry->value_type)) || strcmp(cells[5], values)) {
			fprintf(stderr, "registry row %d: the C entry differs\n", rows + 1);
			bad++;
		}
		rows++;
	}
	fclose(file);
	if (rows != XR_TELEMETRY_REGISTRY_COUNT) {
		fprintf(stderr, "registry: %d rows, the C has %d entries\n", rows, XR_TELEMETRY_REGISTRY_COUNT);
		bad++;
	}
	return bad;
}

static int check_derive(const char *path)
{
	char line[LINE_CAPACITY];
	FILE *file = open_with_header(path, line);
	int rows = 0, bad = 0;
	if (!file)
		return -1;
	while (fgets(line, sizeof line, file)) {
		char *cells[3];
		uint8_t message[512];
		unsigned long long expected;
		if (split(line, cells, 3) != 3) {
			bad++;
			continue;
		}
		expected = strtoull(cells[2], NULL, 10);
		if (strcmp(cells[0], "message_hash") == 0) {
			int length = unhex_bytes(cells[1], strlen(cells[1]), message, sizeof message);
			if (length < 0 || xr_telemetry_message_hash(message, (size_t)length) != expected) {
				fprintf(stderr, "derive row %d: the message hashes to another value\n", rows + 1);
				bad++;
			}
		} else if (strcmp(cells[0], "session_length_bucket") == 0) {
			if (xr_telemetry_session_length_bucket(strtoull(cells[1], NULL, 10)) != expected) {
				fprintf(stderr, "derive row %d: another session length bucket\n", rows + 1);
				bad++;
			}
		} else {
			bad++;
		}
		rows++;
	}
	fclose(file);
	return rows ? bad : 1;
}

static int check_heartbeats(const char *path)
{
	char line[LINE_CAPACITY];
	FILE *file = open_with_header(path, line);
	int rows = 0, bad = 0;
	if (!file)
		return -1;
	while (fgets(line, sizeof line, file)) {
		char *cells[2];
		uint8_t wire[XR_PACKET_SIZE];
		split(line, cells, 2);
		if (unhex_bytes(cells[0], strlen(cells[0]), wire, sizeof wire) != XR_PACKET_SIZE || !refused(wire, XR_PACKET_SIZE)) {
			fprintf(stderr, "heartbeat row %d is read as telemetry\n", rows + 1);
			bad++;
		}
		rows++;
	}
	fclose(file);
	return rows ? bad : 1;
}

int main(int argc, char **argv)
{
	char line[LINE_CAPACITY];
	FILE *file;
	int rows = 0, bad = 0, registry_bad, derive_bad, heartbeat_bad;

	if (argc != 5) {
		fprintf(stderr, "usage: telemetry_golden <telemetry_golden.csv> <telemetry_registry.csv> "
		                "<telemetry_derive_golden.csv> <heartbeat_golden.csv>\n");
		return 2;
	}
	if (!(file = open_with_header(argv[1], line)))
		return 2;
	while (fgets(line, sizeof line, file)) {
		char *cells[3];
		const char *error;
		if (split(line, cells, 3) != 3) {
			fprintf(stderr, "row %d is not hex, record and message\n", rows + 1);
			bad++;
			rows++;
			continue;
		}
		error = row_error(cells[0], cells[1], cells[2]);
		if (error) {
			fprintf(stderr, "row %d: %s\n", rows + 1, error);
			bad++;
		}
		rows++;
	}
	fclose(file);
	registry_bad = check_registry(argv[2]);
	derive_bad = check_derive(argv[3]);
	heartbeat_bad = check_heartbeats(argv[4]);
	if (registry_bad < 0 || derive_bad < 0 || heartbeat_bad < 0)
		return 2;
	if (xr_telemetry_saturate_u16(70000) != 0xFFFFu || xr_telemetry_saturate_u32(0x100000000ull) != 0xFFFFFFFFu ||
	    xr_telemetry_saturate_u16(7) != 7) {
		fprintf(stderr, "saturation wraps\n");
		bad++;
	}

	/* A run that read no rows passes every comparison it made. */
	if (rows == 0) {
		fprintf(stderr, "%s held no rows\n", argv[1]);
		return 2;
	}
	if (bad || registry_bad || derive_bad || heartbeat_bad) {
		fprintf(stderr, "TELEMETRY DIFFERENTIAL FAIL: %d of %d rows, %d registry, %d derive, %d heartbeat\n", bad, rows,
		        registry_bad, derive_bad, heartbeat_bad);
		return 1;
	}
	printf("TELEMETRY DIFFERENTIAL PASS: %d of %d rows match the Lean bytes; registry, derive vectors and heartbeats agree\n",
	       rows, rows);
	return 0;
}
