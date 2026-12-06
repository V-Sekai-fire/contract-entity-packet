import EntityPacket.Classes
import EntityPacket.Gen

namespace EntityPacket

/-! # Anonymous telemetry: command type 2

A client tells the gateway how the game runs for it, so we can make it better, and as little else as
we can. Each packet is one OpenTelemetry record: a set of gauge data points, one span, or one log
record. The gateway turns it into exactly that OTLP record, with the names, units and attribute
values of `TELEMETRY_REGISTRY`, and stamps it with its own receive time.

Only numbers ride the wire. There is no string field, no client clock, no account, no address and no
user agent; a name is a registry id, and a name or attribute that has no id cannot be encoded. That
is the data-minimisation rule: to collect a new thing, append it to the registry in this repository.
Every packet carries `session`, a random number the client draws on each page load or process start
and never stores, and `build`, the client build id, so reports can be grouped without naming anyone.

It is a `command` packet: the same hundred bytes as every frame, `classOwner` exactly `0x80000000`,
`gid` and `hlc` zero. Its fields sit in the command data runs at the offsets written down below, and
every other byte is zero. A decoder refuses a packet in which any byte outside the fields is not
zero, so nothing can ride along. README.md maps each field to its OTLP field. -/

/-- Never reuse or renumber a command type. -/
def COMMAND_TELEMETRY : UInt32 := 2

/-! ## The registry -/

/-- What a registry id names. -/
inductive TelemetryEntryKind where
  /-- A metric reported as an OTLP Gauge; its value is a UInt32 in the entry's unit. -/
  | gauge
  /-- A span name. -/
  | span
  /-- A span attribute key, with the type of its value. -/
  | spanAttribute
  /-- A log record's event name. -/
  | logEvent
  /-- A source file of ours, reported as `code.file.path`. -/
  | codeFile
  deriving DecidableEq, Repr

def TelemetryEntryKind.wireName : TelemetryEntryKind → String
  | .gauge => "gauge" | .span => "span" | .spanAttribute => "span_attribute"
  | .logEvent => "log_event" | .codeFile => "code_file"

/-- How a span attribute's 16-bit value becomes an OTLP AnyValue. An enumeration's value is an index
    into its names and becomes the name as a string. -/
inductive TelemetryValueType where
  | none
  | integer
  | boolean
  | enumeration (names : List String)
  deriving DecidableEq, Repr

def TelemetryValueType.wireName : TelemetryValueType → String
  | .none => "none" | .integer => "integer" | .boolean => "boolean" | .enumeration _ => "enumeration"

def TelemetryValueType.names : TelemetryValueType → List String
  | .enumeration names => names
  | _ => []

/-- Whether a 16-bit value is one this type can carry. -/
def TelemetryValueType.accepts : TelemetryValueType → UInt16 → Bool
  | .none, _ => false
  | .integer, _ => true
  | .boolean, value => value ≤ 1
  | .enumeration names, value => value.toNat < names.length

structure TelemetryEntry where
  id : UInt16
  kind : TelemetryEntryKind
  /-- The OTel name, as the client passes it to the telemetry module. -/
  name : String
  /-- UCUM, as OTel units are; empty when the entry has none. -/
  unit : String
  valueType : TelemetryValueType
  deriving DecidableEq, Repr

def SESSION_LENGTH_BUCKET_NAMES : List String :=
  ["under_1m", "1m_to_5m", "5m_to_15m", "15m_to_30m", "30m_to_1h", "1h_to_2h", "2h_to_4h", "4h_or_more"]

/-- The ids are the contract: append only, never reuse or renumber one. Id 0 names nothing. -/
def TELEMETRY_REGISTRY : List TelemetryEntry := [
  ⟨1, .gauge, "hidama.client.rtt", "ms", .none⟩,
  ⟨2, .gauge, "hidama.client.frame_time.p50", "us", .none⟩,
  ⟨3, .gauge, "hidama.client.frame_time.max", "us", .none⟩,
  ⟨4, .gauge, "hidama.client.corrections", "{correction}", .none⟩,
  ⟨5, .gauge, "hidama.client.snaps", "{snap}", .none⟩,
  ⟨6, .gauge, "hidama.client.cubes_held", "{cube}", .none⟩,
  ⟨7, .span, "hidama.session", "", .none⟩,
  ⟨8, .span, "crash", "", .none⟩,
  ⟨9, .spanAttribute, "hidama.client.renderer", "", .enumeration ["other", "webgpu", "webgl2", "native_desktop"]⟩,
  ⟨10, .spanAttribute, "hidama.client.vr", "", .boolean⟩,
  ⟨11, .spanAttribute, "hidama.session.disconnect_reason", "",
    .enumeration ["other", "closed_by_player", "network_lost", "server_gone", "error"]⟩,
  ⟨12, .spanAttribute, "hidama.client.engine_family", "",
    .enumeration ["other", "chromium", "gecko", "webkit", "godot_desktop"]⟩,
  ⟨13, .spanAttribute, "hidama.session.length_bucket", "", .enumeration SESSION_LENGTH_BUCKET_NAMES⟩,
  ⟨14, .logEvent, "exception", "", .none⟩,
  ⟨15, .logEvent, "hidama.client.log", "", .none⟩
]

def lookupTelemetryEntry (id : UInt16) : Option TelemetryEntry :=
  TELEMETRY_REGISTRY.find? (·.id == id)

def registeredAs (kind : TelemetryEntryKind) (id : UInt16) : Bool :=
  match lookupTelemetryEntry id with
  | some entry => entry.kind == kind
  | none => false

-- Written down, not derived: a renumbered or renamed entry must fail the build.
#guard TELEMETRY_REGISTRY.map (fun entry => (entry.id.toNat, entry.name)) ==
  [(1, "hidama.client.rtt"), (2, "hidama.client.frame_time.p50"), (3, "hidama.client.frame_time.max"),
   (4, "hidama.client.corrections"), (5, "hidama.client.snaps"), (6, "hidama.client.cubes_held"),
   (7, "hidama.session"), (8, "crash"), (9, "hidama.client.renderer"), (10, "hidama.client.vr"),
   (11, "hidama.session.disconnect_reason"), (12, "hidama.client.engine_family"),
   (13, "hidama.session.length_bucket"), (14, "exception"), (15, "hidama.client.log")]
#guard (TELEMETRY_REGISTRY.map (·.id)).eraseDups.length == TELEMETRY_REGISTRY.length
#guard (TELEMETRY_REGISTRY.map (·.name)).eraseDups.length == TELEMETRY_REGISTRY.length
#guard TELEMETRY_REGISTRY.all (·.id != 0)
#guard TELEMETRY_REGISTRY.all fun entry => (entry.kind == .spanAttribute) == (entry.valueType != .none)

/-! ## The message hash

A log carries a hash of its message, never the text, so the gateway can count one message apart from
another without reading it: FNV-1a 32 over the message's UTF-8 bytes (basis 0x811c9dc5, prime
0x01000193, xor then multiply, modulo 2^32), folded to 16 bits as the high half xor the low half. -/

def fnv1a32 (bytes : List UInt8) : UInt32 :=
  bytes.foldl (fun hash byte => (hash ^^^ byte.toUInt32) * 0x01000193) 0x811c9dc5

def foldHash16 (hash : UInt32) : UInt16 := ((hash >>> 16) ^^^ (hash &&& 0xFFFF)).toUInt16

def messageHashOfBytes (bytes : List UInt8) : UInt16 := foldHash16 (fnv1a32 bytes)

def messageHash (message : String) : UInt16 := messageHashOfBytes message.toUTF8.toList

-- The published FNV-1a 32 test vectors (Fowler, Noll and Vo), then the fold.
#guard fnv1a32 [] == 0x811c9dc5
#guard fnv1a32 "a".toUTF8.toList == 0xe40c292c
#guard fnv1a32 "foobar".toUTF8.toList == 0xbf9cf968
#guard messageHash "" == 0x1cd9
#guard messageHash "a" == 0xcd20

/-! ## Session length buckets

The session span reports its length as a bucket as well as its duration; a dashboard groups by the
bucket. The bucket is the count of these bounds, in seconds, that the length reaches. -/

def SESSION_LENGTH_BUCKET_BOUNDS_SECONDS : List Nat := [60, 300, 900, 1800, 3600, 7200, 14400]

def sessionLengthBucket (seconds : Nat) : UInt16 :=
  (SESSION_LENGTH_BUCKET_BOUNDS_SECONDS.filter (· ≤ seconds)).length.toUInt16

#guard SESSION_LENGTH_BUCKET_BOUNDS_SECONDS.length + 1 == SESSION_LENGTH_BUCKET_NAMES.length
#guard [0, 59, 60, 299, 300, 14399, 14400, 4000000000].map sessionLengthBucket == [0, 0, 1, 1, 2, 6, 7, 7]

/-! ## Saturation

A sender clamps a measurement to the field's largest value; it never wraps. -/

def saturateU16 (value : Nat) : UInt16 := (min value 0xFFFF).toUInt16
def saturateU32 (value : Nat) : UInt32 := (min value 0xFFFFFFFF).toUInt32

#guard saturateU16 70000 == 0xFFFF && saturateU16 65535 == 0xFFFF && saturateU16 7 == 7
#guard saturateU32 0x100000000 == 0xFFFFFFFF

/-! ## The three kinds -/

/-- The kind byte. 0 is not a kind, so a zeroed body is refused. -/
def TELEMETRY_KIND_GAUGE : UInt8 := 1
def TELEMETRY_KIND_SPAN : UInt8 := 2
def TELEMETRY_KIND_LOG : UInt8 := 3

/-- The gauge data points of one minute: (metric id, value) pairs in ascending id order. -/
structure TelemetryGauge where
  minuteIndex : UInt16
  metrics : List (UInt16 × UInt32)
  deriving DecidableEq, Repr

/-- OTel span status codes. -/
def SPAN_STATUS_UNSET : UInt8 := 0
def SPAN_STATUS_OK : UInt8 := 1
def SPAN_STATUS_ERROR : UInt8 := 2

/-- One span. Times are whole minutes since the session started, never a clock reading. Attributes are
    (attribute id, value) pairs in ascending id order. -/
structure TelemetrySpan where
  name : UInt16
  startOffsetMinutes : UInt32
  durationMinutes : UInt32
  status : UInt8
  attributes : List (UInt16 × UInt16)
  deriving DecidableEq, Repr

/-- One log record. `severity` is the OTel SeverityNumber, 1 to 24. `codeFile` 0 means no registered
    file; a sender whose top frame is not in a file of ours sends `codeFile`, `line` and `column` 0. `occurrences` counts this record
    since the last one sent. -/
structure TelemetryLog where
  severity : UInt8
  eventName : UInt16
  codeFile : UInt16
  line : UInt32
  column : UInt32
  messageHash : UInt16
  occurrences : UInt16
  deriving DecidableEq, Repr

inductive TelemetryBody where
  | gauge (gauge : TelemetryGauge)
  | span (span : TelemetrySpan)
  | log (log : TelemetryLog)
  deriving DecidableEq, Repr

structure Telemetry where
  session : UInt64
  build : UInt32
  body : TelemetryBody
  deriving DecidableEq, Repr

/-! ## Layout

The common fields open run A. The gauge and span pairs fill the rest of run A, skip the shared fields
at 40-55, and continue in run B; no pair straddles the gap. -/

def TELEMETRY_OFF_SESSION : Nat := 4                  -- one UInt64
def TELEMETRY_OFF_BUILD : Nat := 12                   -- one UInt32
def TELEMETRY_OFF_KIND : Nat := 16                    -- one UInt8

def GAUGE_OFF_METRIC_COUNT : Nat := 17                -- one UInt8
def GAUGE_OFF_MINUTE_INDEX : Nat := 18                -- one UInt16
/-- Each slot is a UInt16 metric id and a UInt32 value. -/
def GAUGE_METRIC_SLOTS : List Nat := [20, 26, 32, 56, 62, 68, 74, 80, 86, 92]
def GAUGE_METRIC_SLOT_LEN : Nat := 6

def SPAN_OFF_ATTRIBUTE_COUNT : Nat := 17              -- one UInt8
def SPAN_OFF_NAME : Nat := 18                         -- one UInt16
def SPAN_OFF_START_OFFSET : Nat := 20                 -- one UInt32, minutes
def SPAN_OFF_DURATION : Nat := 24                     -- one UInt32, minutes
def SPAN_OFF_STATUS : Nat := 28                       -- one UInt8; byte 29 stays zero
/-- Each slot is a UInt16 attribute id and a UInt16 value. -/
def SPAN_ATTRIBUTE_SLOTS : List Nat := [30, 34, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92]
def SPAN_ATTRIBUTE_SLOT_LEN : Nat := 4

def LOG_OFF_SEVERITY : Nat := 17                      -- one UInt8
def LOG_OFF_EVENT_NAME : Nat := 18                    -- one UInt16
def LOG_OFF_CODE_FILE : Nat := 20                     -- one UInt16
def LOG_OFF_MESSAGE_HASH : Nat := 22                  -- one UInt16
def LOG_OFF_LINE : Nat := 24                          -- one UInt32
def LOG_OFF_COLUMN : Nat := 28                        -- one UInt32
def LOG_OFF_OCCURRENCES : Nat := 32                   -- one UInt16

def TELEMETRY_CLASS_OWNER : UInt32 := Class.command.toByte.toUInt32 <<< 24

/-- A packet byte's place in the command data run, which is run A then run B. -/
def commandDataIndex (offset : Nat) : Nat :=
  if offset < COMMAND_DATA_A_OFF + COMMAND_DATA_A_LEN then offset - COMMAND_DATA_A_OFF
  else COMMAND_DATA_A_LEN + (offset - COMMAND_DATA_B_OFF)

/-- The bytes of the run a packet uses: up to and including its last field byte. -/
def usedThrough (lastByte : Nat) : Nat := commandDataIndex lastByte + 1

def gaugeUsed (metricCount : Nat) : Nat :=
  if metricCount == 0 then usedThrough (GAUGE_OFF_MINUTE_INDEX + 1)
  else usedThrough (GAUGE_METRIC_SLOTS[metricCount - 1]! + GAUGE_METRIC_SLOT_LEN - 1)

def spanUsed (attributeCount : Nat) : Nat :=
  if attributeCount == 0 then usedThrough SPAN_OFF_STATUS
  else usedThrough (SPAN_ATTRIBUTE_SLOTS[attributeCount - 1]! + SPAN_ATTRIBUTE_SLOT_LEN - 1)

def LOG_USED : Nat := usedThrough (LOG_OFF_OCCURRENCES + 1)

def telemetrySubIndex (used : Nat) : UInt32 := (used.toUInt32 <<< 16) ||| COMMAND_TELEMETRY

-- Written down, not derived: these numbers are on the wire.
#guard [TELEMETRY_OFF_SESSION, TELEMETRY_OFF_BUILD, TELEMETRY_OFF_KIND] == [4, 12, 16]
#guard [GAUGE_OFF_METRIC_COUNT, GAUGE_OFF_MINUTE_INDEX] == [17, 18]
#guard [SPAN_OFF_ATTRIBUTE_COUNT, SPAN_OFF_NAME, SPAN_OFF_START_OFFSET, SPAN_OFF_DURATION, SPAN_OFF_STATUS] ==
  [17, 18, 20, 24, 28]
#guard [LOG_OFF_SEVERITY, LOG_OFF_EVENT_NAME, LOG_OFF_CODE_FILE, LOG_OFF_MESSAGE_HASH, LOG_OFF_LINE,
  LOG_OFF_COLUMN, LOG_OFF_OCCURRENCES] == [17, 18, 20, 22, 24, 28, 32]
#guard TELEMETRY_CLASS_OWNER == 0x80000000
#guard (List.range 11).map gaugeUsed == [16, 22, 28, 34, 42, 48, 54, 60, 66, 72, 78]
#guard (List.range 13).map spanUsed == [25, 30, 34, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76]
#guard LOG_USED == 30
#guard telemetrySubIndex LOG_USED == 0x001E0002
#guard commandSubIndex COMMAND_TELEMETRY LOG_USED.toUInt32 == some (telemetrySubIndex LOG_USED)
#guard (gaugeUsed 10 == COMMAND_DATA_LEN) && spanUsed 12 ≤ COMMAND_DATA_LEN
-- Every slot lies inside run A or inside run B, never across the shared fields.
#guard GAUGE_METRIC_SLOTS.all fun slot =>
  (COMMAND_DATA_A_OFF ≤ slot && slot + GAUGE_METRIC_SLOT_LEN ≤ COMMAND_DATA_A_OFF + COMMAND_DATA_A_LEN)
    || (COMMAND_DATA_B_OFF ≤ slot && slot + GAUGE_METRIC_SLOT_LEN ≤ COMMAND_DATA_B_OFF + COMMAND_DATA_B_LEN)
#guard SPAN_ATTRIBUTE_SLOTS.all fun slot =>
  (COMMAND_DATA_A_OFF ≤ slot && slot + SPAN_ATTRIBUTE_SLOT_LEN ≤ COMMAND_DATA_A_OFF + COMMAND_DATA_A_LEN)
    || (COMMAND_DATA_B_OFF ≤ slot && slot + SPAN_ATTRIBUTE_SLOT_LEN ≤ COMMAND_DATA_B_OFF + COMMAND_DATA_B_LEN)

/-! A record that outgrows one packet (past ten gauge metrics or twelve span attributes) would span
several entity packets at reserved Morton codes at or above 2^30, outside every physical position,
linked by `session` and a part number. Nothing needs it yet. -/

/-! ## Validity, encode and decode -/

def strictlyAscending : List UInt16 → Bool
  | first :: second :: rest => first < second && strictlyAscending (second :: rest)
  | _ => true

def TelemetryBody.valid : TelemetryBody → Bool
  | .gauge gaugeBody =>
    1 ≤ gaugeBody.metrics.length && gaugeBody.metrics.length ≤ GAUGE_METRIC_SLOTS.length
      && strictlyAscending (gaugeBody.metrics.map (·.1))
      && gaugeBody.metrics.all fun (metric, _) => registeredAs .gauge metric
  | .span spanBody =>
    registeredAs .span spanBody.name && spanBody.status ≤ SPAN_STATUS_ERROR
      && spanBody.attributes.length ≤ SPAN_ATTRIBUTE_SLOTS.length
      && strictlyAscending (spanBody.attributes.map (·.1))
      && spanBody.attributes.all fun (attributeId, value) =>
        match lookupTelemetryEntry attributeId with
        | some entry => entry.kind == .spanAttribute && entry.valueType.accepts value
        | none => false
  | .log logBody =>
    1 ≤ logBody.severity && logBody.severity ≤ 24 && registeredAs .logEvent logBody.eventName
      && (logBody.codeFile == 0 || registeredAs .codeFile logBody.codeFile)

def TelemetryBody.kindByte : TelemetryBody → UInt8
  | .gauge _ => TELEMETRY_KIND_GAUGE
  | .span _ => TELEMETRY_KIND_SPAN
  | .log _ => TELEMETRY_KIND_LOG

def TelemetryBody.used : TelemetryBody → Nat
  | .gauge gaugeBody => gaugeUsed gaugeBody.metrics.length
  | .span spanBody => spanUsed spanBody.attributes.length
  | .log _ => LOG_USED

def putU8 (b : Bytes) (offset : Nat) (value : UInt8) : Bytes := b.set! offset value
def getU8 (b : Bytes) (offset : Nat) : UInt8 := b[offset]!
def putU16 (b : Bytes) (offset : Nat) (value : UInt16) : Bytes :=
  (b.set! offset value.toUInt8).set! (offset + 1) (value >>> 8).toUInt8
def getU16 (b : Bytes) (offset : Nat) : UInt16 :=
  b[offset]!.toUInt16 ||| (b[offset + 1]!.toUInt16 <<< 8)

/-- Each field's bytes, as (offset, length): what the decoder allows to be nonzero. -/
def TelemetryBody.fieldBytes : TelemetryBody → List (Nat × Nat)
  | .gauge gaugeBody => [(GAUGE_OFF_METRIC_COUNT, 1), (GAUGE_OFF_MINUTE_INDEX, 2)]
      ++ (GAUGE_METRIC_SLOTS.take gaugeBody.metrics.length).map (·, GAUGE_METRIC_SLOT_LEN)
  | .span spanBody => [(SPAN_OFF_ATTRIBUTE_COUNT, 1), (SPAN_OFF_NAME, 2), (SPAN_OFF_START_OFFSET, 4),
      (SPAN_OFF_DURATION, 4), (SPAN_OFF_STATUS, 1)]
      ++ (SPAN_ATTRIBUTE_SLOTS.take spanBody.attributes.length).map (·, SPAN_ATTRIBUTE_SLOT_LEN)
  | .log _ => [(LOG_OFF_SEVERITY, 1), (LOG_OFF_EVENT_NAME, 2), (LOG_OFF_CODE_FILE, 2),
      (LOG_OFF_MESSAGE_HASH, 2), (LOG_OFF_LINE, 4), (LOG_OFF_COLUMN, 4), (LOG_OFF_OCCURRENCES, 2)]

def Telemetry.fieldBytes (t : Telemetry) : List (Nat × Nat) :=
  [(TELEMETRY_OFF_SESSION, 8), (TELEMETRY_OFF_BUILD, 4), (TELEMETRY_OFF_KIND, 1),
   (OFF_CLASS_OWNER, 4), (OFF_SUB_INDEX, 4)] ++ t.body.fieldBytes

def Telemetry.isFieldByte (t : Telemetry) (index : Nat) : Bool :=
  t.fieldBytes.any fun (offset, length) => offset ≤ index && index < offset + length

/-- The hundred bytes of a telemetry record, or `none` when it is not a valid one. -/
def encodeTelemetry (t : Telemetry) : Option Bytes :=
  if !t.body.valid then none else some <| Id.run do
    let mut b : Bytes := Array.replicate SIZE 0
    b := putU64 b TELEMETRY_OFF_SESSION t.session
    b := putU32 b TELEMETRY_OFF_BUILD t.build
    b := putU8 b TELEMETRY_OFF_KIND t.body.kindByte
    match t.body with
    | .gauge gaugeBody =>
      b := putU8 b GAUGE_OFF_METRIC_COUNT gaugeBody.metrics.length.toUInt8
      b := putU16 b GAUGE_OFF_MINUTE_INDEX gaugeBody.minuteIndex
      for (slot, (metric, value)) in GAUGE_METRIC_SLOTS.zip gaugeBody.metrics do
        b := putU16 b slot metric
        b := putU32 b (slot + 2) value
    | .span spanBody =>
      b := putU8 b SPAN_OFF_ATTRIBUTE_COUNT spanBody.attributes.length.toUInt8
      b := putU16 b SPAN_OFF_NAME spanBody.name
      b := putU32 b SPAN_OFF_START_OFFSET spanBody.startOffsetMinutes
      b := putU32 b SPAN_OFF_DURATION spanBody.durationMinutes
      b := putU8 b SPAN_OFF_STATUS spanBody.status
      for (slot, (attributeId, value)) in SPAN_ATTRIBUTE_SLOTS.zip spanBody.attributes do
        b := putU16 b slot attributeId
        b := putU16 b (slot + 2) value
    | .log logBody =>
      b := putU8 b LOG_OFF_SEVERITY logBody.severity
      b := putU16 b LOG_OFF_EVENT_NAME logBody.eventName
      b := putU16 b LOG_OFF_CODE_FILE logBody.codeFile
      b := putU16 b LOG_OFF_MESSAGE_HASH logBody.messageHash
      b := putU32 b LOG_OFF_LINE logBody.line
      b := putU32 b LOG_OFF_COLUMN logBody.column
      b := putU16 b LOG_OFF_OCCURRENCES logBody.occurrences
    b := putU32 b OFF_CLASS_OWNER TELEMETRY_CLASS_OWNER
    b := putU32 b OFF_SUB_INDEX (telemetrySubIndex t.body.used)
    return b

/-- The decoder's checks, named so that `telemetry_check` can plant a decoder that skips one. -/
inductive TelemetryDecodeCheck where
  | size | classOwner | subIndex | kind | values | padding
  deriving DecidableEq, Repr

/-- The body the kind byte names, read off `b`. `none` for an unknown kind, unless the kind check is
    skipped, when an unknown kind reads as a log. Counts past their slots read as `none`. -/
def readTelemetryBody (b : Bytes) (checkKind : Bool) : Option TelemetryBody :=
  let readGauge : Option TelemetryBody :=
    let count := (getU8 b GAUGE_OFF_METRIC_COUNT).toNat
    if count > GAUGE_METRIC_SLOTS.length then none else
    some (.gauge { minuteIndex := getU16 b GAUGE_OFF_MINUTE_INDEX,
                   metrics := (GAUGE_METRIC_SLOTS.take count).map fun slot => (getU16 b slot, getU32 b (slot + 2)) })
  let readSpan : Option TelemetryBody :=
    let count := (getU8 b SPAN_OFF_ATTRIBUTE_COUNT).toNat
    if count > SPAN_ATTRIBUTE_SLOTS.length then none else
    some (.span { name := getU16 b SPAN_OFF_NAME, startOffsetMinutes := getU32 b SPAN_OFF_START_OFFSET,
                  durationMinutes := getU32 b SPAN_OFF_DURATION, status := getU8 b SPAN_OFF_STATUS,
                  attributes := (SPAN_ATTRIBUTE_SLOTS.take count).map fun slot => (getU16 b slot, getU16 b (slot + 2)) })
  let readLog : Option TelemetryBody :=
    some (.log { severity := getU8 b LOG_OFF_SEVERITY, eventName := getU16 b LOG_OFF_EVENT_NAME,
                 codeFile := getU16 b LOG_OFF_CODE_FILE, line := getU32 b LOG_OFF_LINE,
                 column := getU32 b LOG_OFF_COLUMN, messageHash := getU16 b LOG_OFF_MESSAGE_HASH,
                 occurrences := getU16 b LOG_OFF_OCCURRENCES })
  match (getU8 b TELEMETRY_OFF_KIND).toNat with
  | 1 => readGauge
  | 2 => readSpan
  | 3 => readLog
  | _ => if checkKind then none else readLog

/-- The decoder with one check skipped, or none skipped. Skipping the size check reads a short packet
    as if zero-padded, so no read leaves the array. -/
def decodeTelemetrySkipping (skipped : Option TelemetryDecodeCheck) (input : Bytes) : Option Telemetry :=
  let checks (check : TelemetryDecodeCheck) : Bool := skipped != some check
  let b : Bytes := if input.size < SIZE then input ++ Array.replicate (SIZE - input.size) 0 else input
  if checks .size && input.size != SIZE then none
  else if checks .classOwner && getU32 b OFF_CLASS_OWNER != TELEMETRY_CLASS_OWNER then none
  else if checks .subIndex && (getU32 b OFF_SUB_INDEX &&& 0xFFFF) != COMMAND_TELEMETRY then none
  else match readTelemetryBody b (checks .kind) with
    | none => none
    | some body =>
      let t : Telemetry := { session := getU64 b TELEMETRY_OFF_SESSION, build := getU32 b TELEMETRY_OFF_BUILD, body }
      if checks .values && !body.valid then none
      else if checks .subIndex && getU32 b OFF_SUB_INDEX != telemetrySubIndex body.used then none
      else if checks .padding && !((List.range SIZE).all fun index => t.isFieldByte index || b[index]! == 0) then none
      else some t

/-- The telemetry record in `b`, or `none` when `b` is not exactly one: not `SIZE` bytes, a
    `classOwner` other than `0x80000000`, another command type or another used length, an unknown
    kind, a value the registry does not allow, or a nonzero byte outside the fields. -/
def decodeTelemetry (b : Bytes) : Option Telemetry := decodeTelemetrySkipping none b

/-! ## Text form

The golden vectors hold each record as text as well as bytes; the C and JavaScript tests print the
record they decode in the same form and compare. -/

def pairsText (pairs : List (Nat × Nat)) : String :=
  ";".intercalate (pairs.map fun (id, value) => s!"{id}:{value}")

def Telemetry.text (t : Telemetry) : String :=
  let common := s!"session={t.session} build={t.build}"
  match t.body with
  | .gauge g => s!"gauge {common} minute={g.minuteIndex} metrics=" ++
      pairsText (g.metrics.map fun (id, value) => (id.toNat, value.toNat))
  | .span s => s!"span {common} name={s.name} start={s.startOffsetMinutes} duration={s.durationMinutes} " ++
      s!"status={s.status} attributes=" ++ pairsText (s.attributes.map fun (id, value) => (id.toNat, value.toNat))
  | .log l => s!"log {common} severity={l.severity} event={l.eventName} file={l.codeFile} line={l.line} " ++
      s!"column={l.column} hash={l.messageHash} occurrences={l.occurrences}"

/-! ## Examples and generator -/

def EXAMPLE_TELEMETRY_GAUGE : Telemetry :=
  ⟨0x0123456789abcdef, 42, .gauge ⟨3, [(1, 48), (2, 16700), (3, 41200), (4, 12), (5, 1), (6, 2)]⟩⟩
def EXAMPLE_TELEMETRY_SPAN : Telemetry :=
  ⟨0x0123456789abcdef, 42, .span ⟨7, 0, 1260, SPAN_STATUS_OK, [(9, 1), (10, 0), (11, 1), (12, 2), (13, 3)]⟩⟩
def EXAMPLE_TELEMETRY_LOG : Telemetry :=
  ⟨0x0123456789abcdef, 42, .log ⟨17, 14, 0, 120, 7, messageHash "TypeError: cube is undefined", 3⟩⟩

#guard [EXAMPLE_TELEMETRY_GAUGE, EXAMPLE_TELEMETRY_SPAN, EXAMPLE_TELEMETRY_LOG].all fun t =>
  (encodeTelemetry t).bind decodeTelemetry == some t
#guard messageHash "TypeError: cube is undefined" == 0xf89a
#guard (encodeTelemetry EXAMPLE_TELEMETRY_LOG).map hex == some
  ("00000000efcdab89674523012a00000003110e0000009af87800000007000000030000000000000000000000000000000000" ++
   "008002001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000")

/-- Messages for the generated logs: empty, ASCII, the published FNV inputs, and two- to four-byte
    UTF-8, so a hash over UTF-16 code units differs. -/
def TELEMETRY_SAMPLE_MESSAGES : List String :=
  ["", "a", "foobar", "TypeError: cube is undefined", "Größe überschritten", "立方体が見つかりません", "die 🎲 fell"]

def telemetryMessageFor (n : Nat) : String :=
  let base := TELEMETRY_SAMPLE_MESSAGES[n % TELEMETRY_SAMPLE_MESSAGES.length]!
  if n < 2 * TELEMETRY_SAMPLE_MESSAGES.length then base else base ++ s!" #{n}"

/-- A pseudo-random word for seed `n` and field `k`, spread over every width. -/
def telemetryWord (n k : Nat) : Nat :=
  ((n * 0x9E3779B97F4A7C15 + k * 0xBF58476D1CE4E5B9) % 18446744073709551616) >>> ((n * (k + 3)) % 60)

def registeredIds (kind : TelemetryEntryKind) : List UInt16 :=
  (TELEMETRY_REGISTRY.filter (·.kind == kind)).map (·.id)

/-- A valid record from a seed. Seeds 0-2 are each kind with every field at its smallest, 3-5 at its
    largest; the others vary every field, the pair counts and which ids appear. -/
def mkTelemetry (n : Nat) : Telemetry :=
  let gauges := registeredIds .gauge
  let attributes := registeredIds .spanAttribute
  let attributeValue (id : UInt16) (seed : Nat) : UInt16 :=
    match lookupTelemetryEntry id with
    | some entry => match entry.valueType with
      | .enumeration names => (seed % names.length).toUInt16
      | .boolean => (seed % 2).toUInt16
      | _ => seed.toUInt16
    | none => 0
  let largest (id : UInt16) : UInt16 :=
    match (lookupTelemetryEntry id).map (·.valueType) with
    | some (TelemetryValueType.enumeration names) => (names.length - 1).toUInt16
    | some TelemetryValueType.boolean => 1
    | _ => 0xFFFF
  let chosen {α} (ids : List α) (mask : Nat) : List α :=
    (ids.zipIdx.filter fun (_, index) => (mask >>> index) % 2 == 1).map (·.1)
  match n with
  | 0 => ⟨0, 0, .gauge ⟨0, [(gauges.head!, 0)]⟩⟩
  | 1 => ⟨0, 0, .span ⟨registeredIds .span |>.head!, 0, 0, SPAN_STATUS_UNSET, []⟩⟩
  | 2 => ⟨0, 0, .log ⟨1, registeredIds .logEvent |>.head!, 0, 0, 0, messageHash "", 0⟩⟩
  | 3 => ⟨0xFFFFFFFFFFFFFFFF, 0xFFFFFFFF, .gauge ⟨0xFFFF, gauges.map (·, 0xFFFFFFFF)⟩⟩
  | 4 => ⟨0xFFFFFFFFFFFFFFFF, 0xFFFFFFFF,
      .span ⟨(registeredIds .span).getLast!, 0xFFFFFFFF, 0xFFFFFFFF, SPAN_STATUS_ERROR, attributes.map fun id => (id, largest id)⟩⟩
  | 5 => ⟨0xFFFFFFFFFFFFFFFF, 0xFFFFFFFF,
      .log ⟨24, (registeredIds .logEvent).getLast!, 0, 0xFFFFFFFF, 0xFFFFFFFF, messageHash "a", 0xFFFF⟩⟩
  | _ =>
    let session := (telemetryWord n 0).toUInt64
    let build := (telemetryWord n 1).toUInt32
    match n % 3 with
    | 0 =>
      let picked := chosen gauges (telemetryWord n 2)
      let picked := if picked.isEmpty then [gauges[n % gauges.length]!] else picked
      ⟨session, build, .gauge ⟨(telemetryWord n 3).toUInt16,
        picked.zipIdx.map fun (id, index) => (id, (telemetryWord n (index + 4)).toUInt32)⟩⟩
    | 1 =>
      let spans := registeredIds .span
      ⟨session, build, .span ⟨spans[n % spans.length]!, (telemetryWord n 2).toUInt32, (telemetryWord n 3).toUInt32,
        (n % 3).toUInt8, (chosen attributes (telemetryWord n 4)).zipIdx.map fun (id, index) =>
          (id, attributeValue id (telemetryWord n (index + 5)))⟩⟩
    | _ =>
      let events := registeredIds .logEvent
      ⟨session, build, .log ⟨(n % 24 + 1).toUInt8, events[n % events.length]!, 0, (telemetryWord n 2).toUInt32,
        (telemetryWord n 3).toUInt32, messageHash (telemetryMessageFor n), (telemetryWord n 4).toUInt16⟩⟩

/-- The message a generated log hashed, for the golden vectors. -/
def mkTelemetryMessage (n : Nat) : Option String :=
  match n with
  | 2 => some ""
  | 5 => some "a"
  | _ => if n ≥ 6 && n % 3 == 2 then some (telemetryMessageFor n) else none

#guard (List.range 64).all fun n => (mkTelemetry n).body.valid

end EntityPacket
