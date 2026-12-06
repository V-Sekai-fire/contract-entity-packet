import EntityPacket.Telemetry
import EntityPacket.Heartbeat
open EntityPacket

/-- Telemetry's properties on a deterministic sweep, and the packets it must refuse. Each control is
    the real decoder with one check skipped: `telemetry_check plant-<check>` runs the same properties
    against it and must fail, or the property that should catch it proves nothing. -/

def SWEEP : Nat := 50000

def GOLDEN : Array Bytes := (List.range 64).toArray.map fun n => (encodeTelemetry (mkTelemetry n)).getD #[]

def setByte (b : Bytes) (index : Nat) (value : UInt8) : Bytes := b.set! index value

/-- Every byte outside the fields, `classOwner` and `subIndex` is zero. -/
def layoutHolds (t : Telemetry) : Bool :=
  match encodeTelemetry t with
  | none => false
  | some b => b.size == SIZE && (List.range SIZE).all fun index => t.isFieldByte index || b[index]! == 0

def isKind (kind : UInt8) (b : Bytes) : Bool := b[TELEMETRY_OFF_KIND]! == kind

/-- The packets that must not decode, by what is wrong with them. -/
def impostorFamilies : List (String × Array Bytes) :=
  let truncated := GOLDEN.map fun b => b.extract 0 (SIZE - 1)
  let long := GOLDEN.map fun b => b.push 0
  let unknownKind := (GOLDEN.filter (isKind TELEMETRY_KIND_LOG)).flatMap fun b =>
    #[0, 4, 5, 128, 255].map fun kind => setByte b TELEMETRY_OFF_KIND kind
  let padding := ((List.range 64).toArray.zip GOLDEN).flatMap fun (n, b) =>
    let t := mkTelemetry n
    ((List.range SIZE).filter (!t.isFieldByte ·)).toArray.map fun index => setByte b index 1
  let heartbeats := (List.range 64).toArray.map fun n => encodeHeartbeat (mkHeartbeat n)
  -- A telemetry body under the heartbeat's subIndex: only subIndex tells them apart.
  let heartbeatSubIndex := GOLDEN.map fun b => putU32 b OFF_SUB_INDEX HEARTBEAT_SUB_INDEX
  let otherUsed := GOLDEN.map fun b => putU32 b OFF_SUB_INDEX (getU32 b OFF_SUB_INDEX + 0x10000)
  let otherClass := GOLDEN.flatMap fun b =>
    #[0, 1, 4, 7, 127, 129, 255].map fun classByte => setByte b (OFF_CLASS_OWNER + 3) classByte
  let ownerBits := GOLDEN.map fun b => setByte b OFF_CLASS_OWNER 1
  let badValues :=
    (GOLDEN.filter (isKind TELEMETRY_KIND_LOG)).flatMap (fun b =>
      #[setByte b LOG_OFF_SEVERITY 0, setByte b LOG_OFF_SEVERITY 25, putU16 b LOG_OFF_EVENT_NAME 1,
        putU16 b LOG_OFF_CODE_FILE 1, putU16 b LOG_OFF_EVENT_NAME 0x7FFF])
    ++ (GOLDEN.filter (isKind TELEMETRY_KIND_SPAN)).flatMap (fun b =>
      #[setByte b SPAN_OFF_STATUS 3, putU16 b SPAN_OFF_NAME 1, putU16 b SPAN_OFF_NAME 0])
    ++ (GOLDEN.filter (isKind TELEMETRY_KIND_GAUGE)).flatMap (fun b =>
      #[putU16 b GAUGE_METRIC_SLOTS[0]! 0x7FFF, putU16 b GAUGE_METRIC_SLOTS[0]! 7])
    -- The span with every attribute: renderer past its last name, vr 2, then renderer and vr swapped.
    ++ #[putU16 GOLDEN[4]! (SPAN_ATTRIBUTE_SLOTS[0]! + 2) 4, putU16 GOLDEN[4]! (SPAN_ATTRIBUTE_SLOTS[1]! + 2) 2,
         let swapped := putU16 (putU16 GOLDEN[4]! SPAN_ATTRIBUTE_SLOTS[0]! 10) (SPAN_ATTRIBUTE_SLOTS[0]! + 2) 1
         putU16 (putU16 swapped SPAN_ATTRIBUTE_SLOTS[1]! 9) (SPAN_ATTRIBUTE_SLOTS[1]! + 2) 3]
  [("truncated", truncated), ("one byte long", long), ("unknown kind", unknownKind),
   ("nonzero padding byte", padding), ("heartbeat", heartbeats), ("telemetry body under the heartbeat's subIndex", heartbeatSubIndex),
   ("another used length", otherUsed), ("another class", otherClass), ("owner bits set", ownerBits),
   ("value the registry refuses", badValues)]

/-- Every single-byte change to a golden packet either is refused or decodes to a record that encodes
    to exactly the changed bytes: no byte can carry anything the record does not. -/
def mutationsHold (read : Bytes → Option Telemetry) : Nat := Id.run do
  let mut bad := 0
  for b in GOLDEN do
    for index in [0:SIZE] do
      for delta in [1, 0x80, 0xFF] do
        let changed := setByte b index (b[index]! ^^^ delta.toUInt8)
        match read changed with
        | none => pure ()
        | some t => if encodeTelemetry t != some changed then bad := bad + 1
  return bad

def plantOf : List String → Option TelemetryDecodeCheck
  | [] => none
  | argument :: rest =>
    match argument with
    | "plant-size" => some .size
    | "plant-class-owner" => some .classOwner
    | "plant-sub-index" => some .subIndex
    | "plant-kind" => some .kind
    | "plant-values" => some .values
    | "plant-padding" => some .padding
    | _ => plantOf rest

def main (args : List String) : IO UInt32 := do
  let plant := plantOf args
  if args.any (·.startsWith "plant") && plant.isNone then
    IO.println s!"unknown plant: {args}"
    return 2
  let read := decodeTelemetrySkipping plant
  let mut roundtripBad := 0
  let mut layoutBad := 0
  for n in [0:SWEEP] do
    let t := mkTelemetry n
    if (encodeTelemetry t).bind read != some t then roundtripBad := roundtripBad + 1
    if !layoutHolds t then layoutBad := layoutBad + 1
  IO.println s!"telemetry roundtrip: {SWEEP - roundtripBad}/{SWEEP} decode to the record encoded, every kind"
  IO.println s!"telemetry layout: {SWEEP - layoutBad}/{SWEEP} zero outside the fields, classOwner and subIndex"
  let mut impostorsRead := 0
  for (family, packets) in impostorFamilies do
    let accepted := (packets.filter fun b => (read b).isSome).size
    IO.println s!"refused, {family}: {packets.size - accepted}/{packets.size}"
    impostorsRead := impostorsRead + accepted
  let mutationsBad := mutationsHold read
  IO.println s!"single-byte changes that carry something the record does not: {mutationsBad}"
  let kinds := (List.range 64).map fun n => (mkTelemetry n).body.kindByte
  let everyKind := [TELEMETRY_KIND_GAUGE, TELEMETRY_KIND_SPAN, TELEMETRY_KIND_LOG].all kinds.contains
  if !everyKind then IO.println "the golden seeds miss a kind"
  if roundtripBad > 0 || layoutBad > 0 || impostorsRead > 0 || mutationsBad > 0 || !everyKind then
    IO.println s!"telemetry_check FAIL{match plant with | some check => s!" (planted: a decoder that skips its {repr check} check)" | none => ""}"
    return 1
  IO.println "telemetry_check: PASS"
  return 0
