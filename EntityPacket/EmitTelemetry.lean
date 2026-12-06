import EntityPacket.Telemetry
import EntityPacket.EmitHeartbeat

namespace EntityPacket

/-! Telemetry, command type 2, as C and as JavaScript. `Telemetry.lean` is the only place the layout
    and the registry are written: every offset, slot, length and registry entry below is printed from
    it, never typed in. `test/telemetry_golden.c` and `test/telemetry_golden.mjs` against
    `telemetry_golden.csv`, `telemetry_registry.csv` and `telemetry_derive_golden.csv` make each a
    claim about bytes. -/

def numberList (values : List Nat) : String := ", ".intercalate (values.map toString)

/-- A C or JavaScript string literal. Registry names and units are ASCII without quotes or backslashes. -/
def quoted (text : String) : String := "\"" ++ text ++ "\""

#guard TELEMETRY_REGISTRY.all fun entry =>
  (entry.name :: entry.unit :: entry.valueType.names).all fun text =>
    text.all fun character => character.toNat ≥ 32 && character.toNat < 127 && character != '"' && character != '\\'

def registryConstantName (entry : TelemetryEntry) : String :=
  "XR_TELEMETRY_ID_" ++ (entry.name.map fun character => if character == '.' then '_' else character.toUpper)

def TelemetryEntryKind.number : TelemetryEntryKind → Nat
  | .gauge => 1 | .span => 2 | .spanAttribute => 3 | .logEvent => 4 | .codeFile => 5

def TelemetryValueType.number : TelemetryValueType → Nat
  | .none => 0 | .integer => 1 | .boolean => 2 | .enumeration _ => 3

def ENTRY_KINDS : List TelemetryEntryKind := [.gauge, .span, .spanAttribute, .logEvent, .codeFile]
def VALUE_TYPES : List TelemetryValueType := [.none, .integer, .boolean, .enumeration []]

def fillTelemetryConstants (template : String) : String :=
  [("@SIZE@", toString SIZE),
   ("@OFF_CLASS_OWNER@", toString OFF_CLASS_OWNER),
   ("@OFF_SUB_INDEX@", toString OFF_SUB_INDEX),
   ("@COMMAND_TELEMETRY@", toString COMMAND_TELEMETRY.toNat),
   ("@CLASS_OWNER@", hexWord TELEMETRY_CLASS_OWNER),
   ("@KIND_GAUGE@", toString TELEMETRY_KIND_GAUGE.toNat),
   ("@KIND_SPAN@", toString TELEMETRY_KIND_SPAN.toNat),
   ("@KIND_LOG@", toString TELEMETRY_KIND_LOG.toNat),
   ("@STATUS_UNSET@", toString SPAN_STATUS_UNSET.toNat),
   ("@STATUS_OK@", toString SPAN_STATUS_OK.toNat),
   ("@STATUS_ERROR@", toString SPAN_STATUS_ERROR.toNat),
   ("@OFF_SESSION@", toString TELEMETRY_OFF_SESSION),
   ("@OFF_BUILD@", toString TELEMETRY_OFF_BUILD),
   ("@OFF_KIND@", toString TELEMETRY_OFF_KIND),
   ("@OFF_GAUGE_METRIC_COUNT@", toString GAUGE_OFF_METRIC_COUNT),
   ("@OFF_GAUGE_MINUTE_INDEX@", toString GAUGE_OFF_MINUTE_INDEX),
   ("@OFF_SPAN_ATTRIBUTE_COUNT@", toString SPAN_OFF_ATTRIBUTE_COUNT),
   ("@OFF_SPAN_NAME@", toString SPAN_OFF_NAME),
   ("@OFF_SPAN_START_OFFSET@", toString SPAN_OFF_START_OFFSET),
   ("@OFF_SPAN_DURATION@", toString SPAN_OFF_DURATION),
   ("@OFF_SPAN_STATUS@", toString SPAN_OFF_STATUS),
   ("@OFF_LOG_SEVERITY@", toString LOG_OFF_SEVERITY),
   ("@OFF_LOG_EVENT_NAME@", toString LOG_OFF_EVENT_NAME),
   ("@OFF_LOG_CODE_FILE@", toString LOG_OFF_CODE_FILE),
   ("@OFF_LOG_MESSAGE_HASH@", toString LOG_OFF_MESSAGE_HASH),
   ("@OFF_LOG_LINE@", toString LOG_OFF_LINE),
   ("@OFF_LOG_COLUMN@", toString LOG_OFF_COLUMN),
   ("@OFF_LOG_OCCURRENCES@", toString LOG_OFF_OCCURRENCES),
   ("@GAUGE_CAPACITY@", toString GAUGE_METRIC_SLOTS.length),
   ("@SPAN_CAPACITY@", toString SPAN_ATTRIBUTE_SLOTS.length),
   ("@GAUGE_SLOTS@", numberList GAUGE_METRIC_SLOTS),
   ("@SPAN_SLOTS@", numberList SPAN_ATTRIBUTE_SLOTS),
   ("@GAUGE_USED@", numberList ((List.range (GAUGE_METRIC_SLOTS.length + 1)).map gaugeUsed)),
   ("@SPAN_USED@", numberList ((List.range (SPAN_ATTRIBUTE_SLOTS.length + 1)).map spanUsed)),
   ("@LOG_USED@", toString LOG_USED),
   ("@BUCKET_BOUNDS@", numberList SESSION_LENGTH_BUCKET_BOUNDS_SECONDS),
   ("@BUCKET_BOUND_COUNT@", toString SESSION_LENGTH_BUCKET_BOUNDS_SECONDS.length),
   ("@REGISTRY_COUNT@", toString TELEMETRY_REGISTRY.length)].foldl
    (fun text (name, value) => text.replace name value) template

def registryC : String :=
  let kinds := "\n".intercalate (ENTRY_KINDS.map fun kind =>
    s!"#define XR_TELEMETRY_ENTRY_{kind.wireName.toUpper} {kind.number}")
  let valueTypes := "\n".intercalate (VALUE_TYPES.map fun valueType =>
    s!"#define XR_TELEMETRY_VALUE_{valueType.wireName.toUpper} {valueType.number}")
  let ids := "\n".intercalate (TELEMETRY_REGISTRY.map fun entry => s!"#define {registryConstantName entry} {entry.id}")
  let names := "\n".intercalate ((TELEMETRY_REGISTRY.filter (!·.valueType.names.isEmpty)).map fun entry =>
    s!"static const char *const xr_telemetry_values_{entry.id}[] = \{{", ".intercalate (entry.valueType.names.map quoted)}};")
  let rows := "\n".intercalate (TELEMETRY_REGISTRY.map fun entry =>
    let values := if entry.valueType.names.isEmpty then "NULL" else s!"xr_telemetry_values_{entry.id}"
    s!"\t\{{entry.id}, {entry.kind.number}, {entry.valueType.number}, {entry.valueType.names.length}, {quoted entry.name}, {quoted entry.unit}, {values}},")
  s!"{kinds}\n\n{valueTypes}\n\n{ids}\n\n{names}\n\nstatic const xr_telemetry_entry_t xr_telemetry_registry[XR_TELEMETRY_REGISTRY_COUNT] = \{\n{rows}\n};\n"

def telemetryCTemplate : String := r#"/* entity_telemetry.h -- anonymous telemetry, command type 2 of the 100-byte entity packet, in C.
 *
 * GENERATED by `lake exe packet_emit` in V-Sekai-fire/contract-entity-packet.
 * Do not edit: edit EntityPacket/Telemetry.lean, where the layout and the registry are specified and
 * where telemetry_check holds them, then emit again.
 *
 * One packet is one OpenTelemetry record: gauge data points, one span, or one log record. Names are
 * registry ids; a name without an id cannot be encoded. There is no text and no client clock. A
 * decoder refuses any packet with a nonzero byte outside the fields.
 *
 * SPDX-License-Identifier: MIT
 */
#ifndef XR_ENTITY_TELEMETRY_H
#define XR_ENTITY_TELEMETRY_H

#include <stddef.h>
#include <stdint.h>

#include "xr_grid_entity_packet.h"

#ifdef __cplusplus
extern "C" {
#endif

#define XR_COMMAND_TELEMETRY @COMMAND_TELEMETRY@
#define XR_TELEMETRY_CLASS_OWNER @CLASS_OWNER@u

#define XR_TELEMETRY_KIND_GAUGE @KIND_GAUGE@
#define XR_TELEMETRY_KIND_SPAN @KIND_SPAN@
#define XR_TELEMETRY_KIND_LOG @KIND_LOG@

/* OTel span status codes. */
#define XR_TELEMETRY_STATUS_UNSET @STATUS_UNSET@
#define XR_TELEMETRY_STATUS_OK @STATUS_OK@
#define XR_TELEMETRY_STATUS_ERROR @STATUS_ERROR@

#define XR_TELEMETRY_OFF_SESSION @OFF_SESSION@
#define XR_TELEMETRY_OFF_BUILD @OFF_BUILD@
#define XR_TELEMETRY_OFF_KIND @OFF_KIND@
#define XR_TELEMETRY_OFF_GAUGE_METRIC_COUNT @OFF_GAUGE_METRIC_COUNT@
#define XR_TELEMETRY_OFF_GAUGE_MINUTE_INDEX @OFF_GAUGE_MINUTE_INDEX@
#define XR_TELEMETRY_OFF_SPAN_ATTRIBUTE_COUNT @OFF_SPAN_ATTRIBUTE_COUNT@
#define XR_TELEMETRY_OFF_SPAN_NAME @OFF_SPAN_NAME@
#define XR_TELEMETRY_OFF_SPAN_START_OFFSET @OFF_SPAN_START_OFFSET@
#define XR_TELEMETRY_OFF_SPAN_DURATION @OFF_SPAN_DURATION@
#define XR_TELEMETRY_OFF_SPAN_STATUS @OFF_SPAN_STATUS@
#define XR_TELEMETRY_OFF_LOG_SEVERITY @OFF_LOG_SEVERITY@
#define XR_TELEMETRY_OFF_LOG_EVENT_NAME @OFF_LOG_EVENT_NAME@
#define XR_TELEMETRY_OFF_LOG_CODE_FILE @OFF_LOG_CODE_FILE@
#define XR_TELEMETRY_OFF_LOG_MESSAGE_HASH @OFF_LOG_MESSAGE_HASH@
#define XR_TELEMETRY_OFF_LOG_LINE @OFF_LOG_LINE@
#define XR_TELEMETRY_OFF_LOG_COLUMN @OFF_LOG_COLUMN@
#define XR_TELEMETRY_OFF_LOG_OCCURRENCES @OFF_LOG_OCCURRENCES@

#define XR_TELEMETRY_GAUGE_CAPACITY @GAUGE_CAPACITY@
#define XR_TELEMETRY_SPAN_CAPACITY @SPAN_CAPACITY@
#define XR_TELEMETRY_LOG_USED @LOG_USED@
#define XR_TELEMETRY_REGISTRY_COUNT @REGISTRY_COUNT@
#define XR_TELEMETRY_SESSION_LENGTH_BOUND_COUNT @BUCKET_BOUND_COUNT@

/* Slot offsets: a gauge slot is a uint16 metric id and a uint32 value, a span slot a uint16 attribute
 * id and a uint16 value. The used tables give sub_index's used length for each pair count. */
static const uint8_t xr_telemetry_gauge_slots[XR_TELEMETRY_GAUGE_CAPACITY] = {@GAUGE_SLOTS@};
static const uint8_t xr_telemetry_span_slots[XR_TELEMETRY_SPAN_CAPACITY] = {@SPAN_SLOTS@};
static const uint8_t xr_telemetry_gauge_used[XR_TELEMETRY_GAUGE_CAPACITY + 1] = {@GAUGE_USED@};
static const uint8_t xr_telemetry_span_used[XR_TELEMETRY_SPAN_CAPACITY + 1] = {@SPAN_USED@};
static const uint32_t xr_telemetry_session_length_bounds[XR_TELEMETRY_SESSION_LENGTH_BOUND_COUNT] = {@BUCKET_BOUNDS@};

typedef struct {
	uint16_t id;
	uint8_t kind; /* XR_TELEMETRY_ENTRY_* */
	uint8_t value_type; /* XR_TELEMETRY_VALUE_*, for a span attribute */
	uint8_t value_count; /* the names of an enumeration */
	const char *name; /* the OTel name */
	const char *unit; /* UCUM; "" when none */
	const char *const *value_names;
} xr_telemetry_entry_t;

@REGISTRY@
typedef struct {
	uint16_t id;
	uint32_t value;
} xr_telemetry_metric_t;

typedef struct {
	uint16_t id;
	uint16_t value;
} xr_telemetry_attribute_t;

/* One record. Only the fields of `kind` are read or written; pairs are in ascending id order. */
typedef struct {
	uint64_t session; /* random per page load or process start, never stored */
	uint32_t build;
	uint8_t kind;
	/* gauge */
	uint16_t minute_index;
	uint8_t metric_count;
	xr_telemetry_metric_t metrics[XR_TELEMETRY_GAUGE_CAPACITY];
	/* span: times are whole minutes since the session started */
	uint16_t span_name;
	uint32_t start_offset_minutes;
	uint32_t duration_minutes;
	uint8_t status;
	uint8_t attribute_count;
	xr_telemetry_attribute_t attributes[XR_TELEMETRY_SPAN_CAPACITY];
	/* log */
	uint8_t severity; /* OTel SeverityNumber, 1 to 24 */
	uint16_t event_name;
	uint16_t code_file; /* 0: not a file of ours */
	uint32_t line;
	uint32_t column;
	uint16_t message_hash;
	uint16_t occurrences;
} xr_telemetry_t;

static inline uint16_t xr_telemetry_saturate_u16(uint64_t value) { return value > 0xFFFFu ? 0xFFFFu : (uint16_t)value; }
static inline uint32_t xr_telemetry_saturate_u32(uint64_t value) { return value > 0xFFFFFFFFu ? 0xFFFFFFFFu : (uint32_t)value; }

/* FNV-1a 32 over the message's UTF-8 bytes, folded to 16 bits: high half xor low half. */
static inline uint16_t xr_telemetry_message_hash(const uint8_t *utf8, size_t length) {
	uint32_t hash = 0x811c9dc5u;
	for (size_t i = 0; i < length; i++) hash = (hash ^ utf8[i]) * 0x01000193u;
	return (uint16_t)((hash >> 16) ^ (hash & 0xFFFFu));
}

static inline uint16_t xr_telemetry_session_length_bucket(uint64_t seconds) {
	uint16_t bucket = 0;
	for (int i = 0; i < XR_TELEMETRY_SESSION_LENGTH_BOUND_COUNT; i++)
		if (seconds >= xr_telemetry_session_length_bounds[i]) bucket++;
	return bucket;
}

static inline const xr_telemetry_entry_t *xr_telemetry_lookup(uint16_t id) {
	for (int i = 0; i < XR_TELEMETRY_REGISTRY_COUNT; i++)
		if (xr_telemetry_registry[i].id == id) return &xr_telemetry_registry[i];
	return NULL;
}

static inline int xr_telemetry_registered_as(uint8_t kind, uint16_t id) {
	const xr_telemetry_entry_t *entry = xr_telemetry_lookup(id);
	return entry && entry->kind == kind;
}

static inline int xr_telemetry_attribute_accepts(uint16_t id, uint16_t value) {
	const xr_telemetry_entry_t *entry = xr_telemetry_lookup(id);
	if (!entry || entry->kind != XR_TELEMETRY_ENTRY_SPAN_ATTRIBUTE) return 0;
	switch (entry->value_type) {
		case XR_TELEMETRY_VALUE_INTEGER: return 1;
		case XR_TELEMETRY_VALUE_BOOLEAN: return value <= 1;
		case XR_TELEMETRY_VALUE_ENUMERATION: return value < entry->value_count;
		default: return 0;
	}
}

/* 1 when the record can be encoded: every name registered with its kind, values in range, pairs ascending. */
static inline int xr_telemetry_valid(const xr_telemetry_t *t) {
	switch (t->kind) {
		case XR_TELEMETRY_KIND_GAUGE:
			if (t->metric_count < 1 || t->metric_count > XR_TELEMETRY_GAUGE_CAPACITY) return 0;
			for (int i = 0; i < t->metric_count; i++) {
				if (!xr_telemetry_registered_as(XR_TELEMETRY_ENTRY_GAUGE, t->metrics[i].id)) return 0;
				if (i > 0 && t->metrics[i - 1].id >= t->metrics[i].id) return 0;
			}
			return 1;
		case XR_TELEMETRY_KIND_SPAN:
			if (!xr_telemetry_registered_as(XR_TELEMETRY_ENTRY_SPAN, t->span_name)) return 0;
			if (t->status > XR_TELEMETRY_STATUS_ERROR || t->attribute_count > XR_TELEMETRY_SPAN_CAPACITY) return 0;
			for (int i = 0; i < t->attribute_count; i++) {
				if (!xr_telemetry_attribute_accepts(t->attributes[i].id, t->attributes[i].value)) return 0;
				if (i > 0 && t->attributes[i - 1].id >= t->attributes[i].id) return 0;
			}
			return 1;
		case XR_TELEMETRY_KIND_LOG:
			return t->severity >= 1 && t->severity <= 24 && xr_telemetry_registered_as(XR_TELEMETRY_ENTRY_LOG_EVENT, t->event_name) &&
			       (t->code_file == 0 || xr_telemetry_registered_as(XR_TELEMETRY_ENTRY_CODE_FILE, t->code_file));
		default:
			return 0;
	}
}

/* 1 and XR_PACKET_SIZE bytes at `out` when the record is valid; 0 and `out` untouched when not. */
static inline int xr_telemetry_encode(const xr_telemetry_t *t, uint8_t *out) {
	uint32_t used = 0;
	if (!xr_telemetry_valid(t)) return 0;
	for (int i = 0; i < XR_PACKET_SIZE; i++) out[i] = 0;
	xr__pu64(out + XR_TELEMETRY_OFF_SESSION, t->session);
	xr__pu32(out + XR_TELEMETRY_OFF_BUILD, t->build);
	out[XR_TELEMETRY_OFF_KIND] = t->kind;
	switch (t->kind) {
		case XR_TELEMETRY_KIND_GAUGE:
			out[XR_TELEMETRY_OFF_GAUGE_METRIC_COUNT] = t->metric_count;
			out[XR_TELEMETRY_OFF_GAUGE_MINUTE_INDEX] = (uint8_t)t->minute_index;
			out[XR_TELEMETRY_OFF_GAUGE_MINUTE_INDEX + 1] = (uint8_t)(t->minute_index >> 8);
			for (int i = 0; i < t->metric_count; i++) {
				uint8_t *slot = out + xr_telemetry_gauge_slots[i];
				slot[0] = (uint8_t)t->metrics[i].id;
				slot[1] = (uint8_t)(t->metrics[i].id >> 8);
				xr__pu32(slot + 2, t->metrics[i].value);
			}
			used = xr_telemetry_gauge_used[t->metric_count];
			break;
		case XR_TELEMETRY_KIND_SPAN:
			out[XR_TELEMETRY_OFF_SPAN_ATTRIBUTE_COUNT] = t->attribute_count;
			out[XR_TELEMETRY_OFF_SPAN_NAME] = (uint8_t)t->span_name;
			out[XR_TELEMETRY_OFF_SPAN_NAME + 1] = (uint8_t)(t->span_name >> 8);
			xr__pu32(out + XR_TELEMETRY_OFF_SPAN_START_OFFSET, t->start_offset_minutes);
			xr__pu32(out + XR_TELEMETRY_OFF_SPAN_DURATION, t->duration_minutes);
			out[XR_TELEMETRY_OFF_SPAN_STATUS] = t->status;
			for (int i = 0; i < t->attribute_count; i++) {
				uint8_t *slot = out + xr_telemetry_span_slots[i];
				slot[0] = (uint8_t)t->attributes[i].id;
				slot[1] = (uint8_t)(t->attributes[i].id >> 8);
				slot[2] = (uint8_t)t->attributes[i].value;
				slot[3] = (uint8_t)(t->attributes[i].value >> 8);
			}
			used = xr_telemetry_span_used[t->attribute_count];
			break;
		case XR_TELEMETRY_KIND_LOG:
			out[XR_TELEMETRY_OFF_LOG_SEVERITY] = t->severity;
			out[XR_TELEMETRY_OFF_LOG_EVENT_NAME] = (uint8_t)t->event_name;
			out[XR_TELEMETRY_OFF_LOG_EVENT_NAME + 1] = (uint8_t)(t->event_name >> 8);
			out[XR_TELEMETRY_OFF_LOG_CODE_FILE] = (uint8_t)t->code_file;
			out[XR_TELEMETRY_OFF_LOG_CODE_FILE + 1] = (uint8_t)(t->code_file >> 8);
			out[XR_TELEMETRY_OFF_LOG_MESSAGE_HASH] = (uint8_t)t->message_hash;
			out[XR_TELEMETRY_OFF_LOG_MESSAGE_HASH + 1] = (uint8_t)(t->message_hash >> 8);
			xr__pu32(out + XR_TELEMETRY_OFF_LOG_LINE, t->line);
			xr__pu32(out + XR_TELEMETRY_OFF_LOG_COLUMN, t->column);
			out[XR_TELEMETRY_OFF_LOG_OCCURRENCES] = (uint8_t)t->occurrences;
			out[XR_TELEMETRY_OFF_LOG_OCCURRENCES + 1] = (uint8_t)(t->occurrences >> 8);
			used = XR_TELEMETRY_LOG_USED;
			break;
	}
	xr__pu32(out + XR_PACKET_OFF_CLASS_OWNER, XR_TELEMETRY_CLASS_OWNER);
	xr__pu32(out + XR_PACKET_OFF_SUB_INDEX, (used << 16) | XR_COMMAND_TELEMETRY);
	return 1;
}

static inline uint16_t xr__telemetry_gu16(const uint8_t *b) { return (uint16_t)(b[0] | (b[1] << 8)); }

/* 1 and the record in `t` when the `count` bytes at `in` are exactly one; 0 and `t` untouched when not. */
static inline int xr_telemetry_decode(const uint8_t *in, size_t count, xr_telemetry_t *t) {
	xr_telemetry_t read = {0};
	uint8_t again[XR_PACKET_SIZE];
	if (count != XR_PACKET_SIZE || xr__gu32(in + XR_PACKET_OFF_CLASS_OWNER) != XR_TELEMETRY_CLASS_OWNER ||
	    (xr__gu32(in + XR_PACKET_OFF_SUB_INDEX) & 0xFFFFu) != XR_COMMAND_TELEMETRY)
		return 0;
	read.session = xr__gu64(in + XR_TELEMETRY_OFF_SESSION);
	read.build = xr__gu32(in + XR_TELEMETRY_OFF_BUILD);
	read.kind = in[XR_TELEMETRY_OFF_KIND];
	switch (read.kind) {
		case XR_TELEMETRY_KIND_GAUGE:
			read.metric_count = in[XR_TELEMETRY_OFF_GAUGE_METRIC_COUNT];
			if (read.metric_count > XR_TELEMETRY_GAUGE_CAPACITY) return 0;
			read.minute_index = xr__telemetry_gu16(in + XR_TELEMETRY_OFF_GAUGE_MINUTE_INDEX);
			for (int i = 0; i < read.metric_count; i++) {
				read.metrics[i].id = xr__telemetry_gu16(in + xr_telemetry_gauge_slots[i]);
				read.metrics[i].value = xr__gu32(in + xr_telemetry_gauge_slots[i] + 2);
			}
			break;
		case XR_TELEMETRY_KIND_SPAN:
			read.attribute_count = in[XR_TELEMETRY_OFF_SPAN_ATTRIBUTE_COUNT];
			if (read.attribute_count > XR_TELEMETRY_SPAN_CAPACITY) return 0;
			read.span_name = xr__telemetry_gu16(in + XR_TELEMETRY_OFF_SPAN_NAME);
			read.start_offset_minutes = xr__gu32(in + XR_TELEMETRY_OFF_SPAN_START_OFFSET);
			read.duration_minutes = xr__gu32(in + XR_TELEMETRY_OFF_SPAN_DURATION);
			read.status = in[XR_TELEMETRY_OFF_SPAN_STATUS];
			for (int i = 0; i < read.attribute_count; i++) {
				read.attributes[i].id = xr__telemetry_gu16(in + xr_telemetry_span_slots[i]);
				read.attributes[i].value = xr__telemetry_gu16(in + xr_telemetry_span_slots[i] + 2);
			}
			break;
		case XR_TELEMETRY_KIND_LOG:
			read.severity = in[XR_TELEMETRY_OFF_LOG_SEVERITY];
			read.event_name = xr__telemetry_gu16(in + XR_TELEMETRY_OFF_LOG_EVENT_NAME);
			read.code_file = xr__telemetry_gu16(in + XR_TELEMETRY_OFF_LOG_CODE_FILE);
			read.message_hash = xr__telemetry_gu16(in + XR_TELEMETRY_OFF_LOG_MESSAGE_HASH);
			read.line = xr__gu32(in + XR_TELEMETRY_OFF_LOG_LINE);
			read.column = xr__gu32(in + XR_TELEMETRY_OFF_LOG_COLUMN);
			read.occurrences = xr__telemetry_gu16(in + XR_TELEMETRY_OFF_LOG_OCCURRENCES);
			break;
		default:
			return 0;
	}
	/* Encoding again refuses an invalid value; comparing the bytes refuses another used length and
	 * any nonzero byte outside the fields, so nothing rides along. */
	if (!xr_telemetry_encode(&read, again)) return 0;
	for (int i = 0; i < XR_PACKET_SIZE; i++)
		if (again[i] != in[i]) return 0;
	*t = read;
	return 1;
}

#ifdef __cplusplus
}
#endif

#endif
"#

def telemetryC : String := (fillTelemetryConstants telemetryCTemplate).replace "@REGISTRY@" registryC

def registryJs : String :=
  let entries := ",\n".intercalate (TELEMETRY_REGISTRY.map fun entry =>
    let values := "[" ++ ", ".intercalate (entry.valueType.names.map quoted) ++ "]"
    s!"\tObject.freeze(\{ id: {entry.id}, kind: {quoted entry.kind.wireName}, name: {quoted entry.name}, unit: {quoted entry.unit}, valueType: {quoted entry.valueType.wireName}, values: Object.freeze({values}) })")
  s!"export const TELEMETRY_REGISTRY = Object.freeze([\n{entries},\n]);\n"

def telemetryJsTemplate : String := r#"// entity_telemetry.mjs -- anonymous telemetry, command type 2 of the 100-byte entity packet.
//
// GENERATED by `lake exe packet_emit` in V-Sekai-fire/contract-entity-packet.
// Do not edit: edit EntityPacket/Telemetry.lean, then emit again.
//
// One packet is one OpenTelemetry record: gauge data points, one span, or one log record. Names are
// registry ids; a name without an id cannot be encoded. session is a BigInt, every other field a
// Number. The encoder clamps a number to its field's largest value; it never wraps.
//
// SPDX-License-Identifier: MIT

export const PACKET_SIZE = @SIZE@;
export const OFF_CLASS_OWNER = @OFF_CLASS_OWNER@;
export const OFF_SUB_INDEX = @OFF_SUB_INDEX@;
export const COMMAND_TELEMETRY = @COMMAND_TELEMETRY@;
export const TELEMETRY_CLASS_OWNER = @CLASS_OWNER@;
export const TELEMETRY_KIND = Object.freeze({ GAUGE: @KIND_GAUGE@, SPAN: @KIND_SPAN@, LOG: @KIND_LOG@ });
export const SPAN_STATUS = Object.freeze({ UNSET: @STATUS_UNSET@, OK: @STATUS_OK@, ERROR: @STATUS_ERROR@ });
export const TELEMETRY_OFF = Object.freeze({
	SESSION: @OFF_SESSION@,
	BUILD: @OFF_BUILD@,
	KIND: @OFF_KIND@,
	GAUGE_METRIC_COUNT: @OFF_GAUGE_METRIC_COUNT@,
	GAUGE_MINUTE_INDEX: @OFF_GAUGE_MINUTE_INDEX@,
	SPAN_ATTRIBUTE_COUNT: @OFF_SPAN_ATTRIBUTE_COUNT@,
	SPAN_NAME: @OFF_SPAN_NAME@,
	SPAN_START_OFFSET: @OFF_SPAN_START_OFFSET@,
	SPAN_DURATION: @OFF_SPAN_DURATION@,
	SPAN_STATUS: @OFF_SPAN_STATUS@,
	LOG_SEVERITY: @OFF_LOG_SEVERITY@,
	LOG_EVENT_NAME: @OFF_LOG_EVENT_NAME@,
	LOG_CODE_FILE: @OFF_LOG_CODE_FILE@,
	LOG_MESSAGE_HASH: @OFF_LOG_MESSAGE_HASH@,
	LOG_LINE: @OFF_LOG_LINE@,
	LOG_COLUMN: @OFF_LOG_COLUMN@,
	LOG_OCCURRENCES: @OFF_LOG_OCCURRENCES@,
});
export const GAUGE_SLOTS = Object.freeze([@GAUGE_SLOTS@]);
export const SPAN_SLOTS = Object.freeze([@SPAN_SLOTS@]);
export const GAUGE_USED = Object.freeze([@GAUGE_USED@]);
export const SPAN_USED = Object.freeze([@SPAN_USED@]);
export const LOG_USED = @LOG_USED@;
export const SESSION_LENGTH_BOUNDS_SECONDS = Object.freeze([@BUCKET_BOUNDS@]);

@REGISTRY@
const entryById = new Map(TELEMETRY_REGISTRY.map((entry) => [entry.id, entry]));
/** The registry id of an OTel name, or undefined: a name without one cannot be sent. */
export const TELEMETRY_ID = Object.freeze(Object.fromEntries(TELEMETRY_REGISTRY.map((entry) => [entry.name, entry.id])));

const viewOf = (bytes) => new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
const clamp = (value, largest) => Math.min(Math.max(Math.floor(Number(value)) || 0, 0), largest);

/** FNV-1a 32 over UTF-8 bytes, folded to 16 bits: high half xor low half. */
export function telemetryMessageHashBytes(utf8) {
	let hash = 0x811c9dc5;
	for (const byte of utf8) hash = Math.imul(hash ^ byte, 0x01000193) >>> 0;
	return ((hash >>> 16) ^ (hash & 0xffff)) >>> 0;
}

/** The hash of a message string, over its UTF-8 bytes (a lone surrogate encodes as U+FFFD). */
export function telemetryMessageHash(message) {
	return telemetryMessageHashBytes(new TextEncoder().encode(message));
}

export function sessionLengthBucket(seconds) {
	return SESSION_LENGTH_BOUNDS_SECONDS.filter((bound) => seconds >= bound).length;
}

const registeredAs = (kind, id) => entryById.get(id)?.kind === kind;

function attributeAccepts(id, value) {
	const entry = entryById.get(id);
	if (!entry || entry.kind !== "span_attribute") return false;
	switch (entry.valueType) {
		case "integer": return true;
		case "boolean": return value <= 1;
		case "enumeration": return value < entry.values.length;
		default: return false;
	}
}

const ascending = (pairs) => pairs.every((pair, index) => index === 0 || pairs[index - 1].id < pair.id);

/** Whether a record can be encoded: every name registered with its kind, values in range, pairs ascending. */
export function telemetryValid(record) {
	switch (record.kind) {
		case TELEMETRY_KIND.GAUGE:
			return record.metrics.length >= 1 && record.metrics.length <= GAUGE_SLOTS.length && ascending(record.metrics) &&
				record.metrics.every((metric) => registeredAs("gauge", metric.id));
		case TELEMETRY_KIND.SPAN:
			return registeredAs("span", record.name) && record.status <= SPAN_STATUS.ERROR &&
				record.attributes.length <= SPAN_SLOTS.length && ascending(record.attributes) &&
				record.attributes.every((attribute) => attributeAccepts(attribute.id, attribute.value));
		case TELEMETRY_KIND.LOG:
			return record.severity >= 1 && record.severity <= 24 && registeredAs("log_event", record.eventName) &&
				(record.codeFile === 0 || registeredAs("code_file", record.codeFile));
		default:
			return false;
	}
}

/** The PACKET_SIZE bytes of a record, its numbers clamped first. Throws RangeError when it is not valid. */
export function encodeTelemetry(input) {
	const record = clampRecord(input);
	if (!telemetryValid(record)) throw new RangeError("not a valid telemetry record");
	const bytes = new Uint8Array(PACKET_SIZE);
	const view = viewOf(bytes);
	view.setBigUint64(TELEMETRY_OFF.SESSION, record.session, true);
	view.setUint32(TELEMETRY_OFF.BUILD, record.build, true);
	bytes[TELEMETRY_OFF.KIND] = record.kind;
	let used = 0;
	switch (record.kind) {
		case TELEMETRY_KIND.GAUGE:
			bytes[TELEMETRY_OFF.GAUGE_METRIC_COUNT] = record.metrics.length;
			view.setUint16(TELEMETRY_OFF.GAUGE_MINUTE_INDEX, record.minuteIndex, true);
			record.metrics.forEach((metric, index) => {
				view.setUint16(GAUGE_SLOTS[index], metric.id, true);
				view.setUint32(GAUGE_SLOTS[index] + 2, metric.value, true);
			});
			used = GAUGE_USED[record.metrics.length];
			break;
		case TELEMETRY_KIND.SPAN:
			bytes[TELEMETRY_OFF.SPAN_ATTRIBUTE_COUNT] = record.attributes.length;
			view.setUint16(TELEMETRY_OFF.SPAN_NAME, record.name, true);
			view.setUint32(TELEMETRY_OFF.SPAN_START_OFFSET, record.startOffsetMinutes, true);
			view.setUint32(TELEMETRY_OFF.SPAN_DURATION, record.durationMinutes, true);
			bytes[TELEMETRY_OFF.SPAN_STATUS] = record.status;
			record.attributes.forEach((attribute, index) => {
				view.setUint16(SPAN_SLOTS[index], attribute.id, true);
				view.setUint16(SPAN_SLOTS[index] + 2, attribute.value, true);
			});
			used = SPAN_USED[record.attributes.length];
			break;
		case TELEMETRY_KIND.LOG:
			bytes[TELEMETRY_OFF.LOG_SEVERITY] = record.severity;
			view.setUint16(TELEMETRY_OFF.LOG_EVENT_NAME, record.eventName, true);
			view.setUint16(TELEMETRY_OFF.LOG_CODE_FILE, record.codeFile, true);
			view.setUint16(TELEMETRY_OFF.LOG_MESSAGE_HASH, record.messageHash, true);
			view.setUint32(TELEMETRY_OFF.LOG_LINE, record.line, true);
			view.setUint32(TELEMETRY_OFF.LOG_COLUMN, record.column, true);
			view.setUint16(TELEMETRY_OFF.LOG_OCCURRENCES, record.occurrences, true);
			used = LOG_USED;
			break;
	}
	view.setUint32(OFF_CLASS_OWNER, TELEMETRY_CLASS_OWNER, true);
	view.setUint32(OFF_SUB_INDEX, ((used << 16) | COMMAND_TELEMETRY) >>> 0, true);
	return bytes;
}

// Ids and enumerations are not clamped: an out-of-range one must fail validation, not become another.
function clampRecord(record) {
	const common = { kind: record.kind, session: BigInt.asUintN(64, BigInt(record.session)), build: clamp(record.build, 0xffffffff) };
	switch (record.kind) {
		case TELEMETRY_KIND.GAUGE:
			return { ...common, minuteIndex: clamp(record.minuteIndex, 0xffff),
				metrics: record.metrics.map((metric) => ({ id: metric.id, value: clamp(metric.value, 0xffffffff) })) };
		case TELEMETRY_KIND.SPAN:
			return { ...common, name: record.name, startOffsetMinutes: clamp(record.startOffsetMinutes, 0xffffffff),
				durationMinutes: clamp(record.durationMinutes, 0xffffffff), status: record.status,
				attributes: record.attributes.map((attribute) => ({ id: attribute.id, value: attribute.value })) };
		case TELEMETRY_KIND.LOG:
			return { ...common, severity: record.severity, eventName: record.eventName, codeFile: record.codeFile,
				line: clamp(record.line, 0xffffffff), column: clamp(record.column, 0xffffffff),
				messageHash: record.messageHash, occurrences: clamp(record.occurrences, 0xffff) };
		default:
			return common;
	}
}

/** The record in a Uint8Array, or null when it is not exactly one: another size, classOwner, command
 *  type or used length, an unknown kind, a value the registry does not allow, or a nonzero byte outside
 *  the fields. */
export function decodeTelemetry(bytes) {
	if (bytes.byteLength !== PACKET_SIZE) return null;
	const view = viewOf(bytes);
	if (view.getUint32(OFF_CLASS_OWNER, true) !== TELEMETRY_CLASS_OWNER) return null;
	if ((view.getUint32(OFF_SUB_INDEX, true) & 0xffff) !== COMMAND_TELEMETRY) return null;
	const common = { kind: bytes[TELEMETRY_OFF.KIND], session: view.getBigUint64(TELEMETRY_OFF.SESSION, true), build: view.getUint32(TELEMETRY_OFF.BUILD, true) };
	let record;
	switch (common.kind) {
		case TELEMETRY_KIND.GAUGE: {
			const count = bytes[TELEMETRY_OFF.GAUGE_METRIC_COUNT];
			if (count > GAUGE_SLOTS.length) return null;
			record = { ...common, minuteIndex: view.getUint16(TELEMETRY_OFF.GAUGE_MINUTE_INDEX, true),
				metrics: GAUGE_SLOTS.slice(0, count).map((slot) => ({ id: view.getUint16(slot, true), value: view.getUint32(slot + 2, true) })) };
			break;
		}
		case TELEMETRY_KIND.SPAN: {
			const count = bytes[TELEMETRY_OFF.SPAN_ATTRIBUTE_COUNT];
			if (count > SPAN_SLOTS.length) return null;
			record = { ...common, name: view.getUint16(TELEMETRY_OFF.SPAN_NAME, true),
				startOffsetMinutes: view.getUint32(TELEMETRY_OFF.SPAN_START_OFFSET, true),
				durationMinutes: view.getUint32(TELEMETRY_OFF.SPAN_DURATION, true), status: bytes[TELEMETRY_OFF.SPAN_STATUS],
				attributes: SPAN_SLOTS.slice(0, count).map((slot) => ({ id: view.getUint16(slot, true), value: view.getUint16(slot + 2, true) })) };
			break;
		}
		case TELEMETRY_KIND.LOG:
			record = { ...common, severity: bytes[TELEMETRY_OFF.LOG_SEVERITY], eventName: view.getUint16(TELEMETRY_OFF.LOG_EVENT_NAME, true),
				codeFile: view.getUint16(TELEMETRY_OFF.LOG_CODE_FILE, true), line: view.getUint32(TELEMETRY_OFF.LOG_LINE, true),
				column: view.getUint32(TELEMETRY_OFF.LOG_COLUMN, true), messageHash: view.getUint16(TELEMETRY_OFF.LOG_MESSAGE_HASH, true),
				occurrences: view.getUint16(TELEMETRY_OFF.LOG_OCCURRENCES, true) };
			break;
		default:
			return null;
	}
	if (!telemetryValid(record)) return null;
	// Comparing with the record encoded again refuses another used length and any nonzero byte
	// outside the fields, so nothing rides along.
	const again = encodeTelemetry(record);
	if (!again.every((byte, index) => byte === bytes[index])) return null;
	return record;
}
"#

def telemetryJs : String := (fillTelemetryConstants telemetryJsTemplate).replace "@REGISTRY@" registryJs

def TELEMETRY_GOLDEN_ROWS : Nat := 64

def utf8Hex (text : String) : String := hex text.toUTF8.toList.toArray

/-- `hex`, the record as text, and the UTF-8 of the message a log hashed (empty when none is given). -/
def telemetryGolden : String := Id.run do
  let mut out := "hex,record,message_utf8_hex\n"
  for n in [0:TELEMETRY_GOLDEN_ROWS] do
    let t := mkTelemetry n
    let bytes := (encodeTelemetry t).getD #[]
    out := out ++ s!"{hex bytes},{t.text},{((mkTelemetryMessage n).map utf8Hex).getD ""}\n"
  return out

/-- The registry, one row per id; enumeration names joined by `|`. -/
def telemetryRegistryCsv : String :=
  "id,kind,name,unit,value_type,values\n" ++ String.join (TELEMETRY_REGISTRY.map fun entry =>
    s!"{entry.id},{entry.kind.wireName},{entry.name},{entry.unit},{entry.valueType.wireName},{"|".intercalate entry.valueType.names}\n")

def SESSION_LENGTH_SAMPLE_SECONDS : List Nat :=
  [0, 1, 59] ++ SESSION_LENGTH_BUCKET_BOUNDS_SECONDS.flatMap (fun bound => [bound - 1, bound, bound + 1]) ++ [86400, 4294967295]

/-- The inputs of the two things a sender derives, and what they derive to. -/
def telemetryDeriveGolden : String := Id.run do
  let mut out := "function,input,output\n"
  let messages := TELEMETRY_SAMPLE_MESSAGES ++ ((List.range TELEMETRY_GOLDEN_ROWS).filterMap mkTelemetryMessage)
  for message in messages.eraseDups do
    out := out ++ s!"message_hash,{utf8Hex message},{messageHash message}\n"
  for seconds in SESSION_LENGTH_SAMPLE_SECONDS do
    out := out ++ s!"session_length_bucket,{seconds},{sessionLengthBucket seconds}\n"
  return out

end EntityPacket
