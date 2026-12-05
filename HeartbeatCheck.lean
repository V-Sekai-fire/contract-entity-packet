import EntityPacket.Heartbeat
open EntityPacket

/-- The heartbeat's properties on a deterministic sweep. The control is a decoder with one planted
    defect: it trusts `subIndex` and never reads the class byte. `heartbeat_check plant` runs the
    same properties against it and must fail, or they prove nothing. -/

def SWEEP : Nat := 50000

/-- Planted defect: `subIndex` alone. A prop frame whose `subIndex` is 0x00240001 reads as a
    heartbeat, and netphysd puts a prop's zone there. -/
def decodeTrustingSubIndex (b : Bytes) : Option IslandHeartbeat :=
  if b.size == SIZE && getU32 b OFF_SUB_INDEX == HEARTBEAT_SUB_INDEX then some (readHeartbeatFields b) else none

/-- Every byte outside the fields, `classOwner` and `subIndex` is zero, and those two are the heartbeat's. -/
def layoutHolds (h : IslandHeartbeat) : Bool :=
  let b := encodeHeartbeat h
  let used (i : Nat) := (HEARTBEAT_OFF_ZONE ≤ i && i < HEARTBEAT_OFF_ZONE + HEARTBEAT_USED)
    || (OFF_CLASS_OWNER ≤ i && i < OFF_SUB_INDEX + 4)
  b.size == SIZE && (List.range SIZE).all (fun i => used i || b[i]! == 0)
    && getU32 b OFF_CLASS_OWNER == HEARTBEAT_CLASS_OWNER && getU32 b OFF_SUB_INDEX == HEARTBEAT_SUB_INDEX

/-- Packets that must not read as a heartbeat: each golden cube packet with the heartbeat's
    `subIndex` under every other class byte, a command of another type or length, and a heartbeat
    one byte short or one byte long. -/
def impostors : Array Bytes := Id.run do
  let mut out : Array Bytes := #[]
  for n in [0:64] do
    let p := mk n
    for c in [0:256] do
      if c != Class.command.toByte.toNat then
        let classOwner := (UInt32.ofNat c <<< 24) ||| (p.classOwner &&& 0xFFFFFF)
        out := out.push (encode { p with classOwner, subIndex := HEARTBEAT_SUB_INDEX })
    for subIndex in [(HEARTBEAT_USED.toUInt32 <<< 16) ||| 2, ((HEARTBEAT_USED - 1).toUInt32 <<< 16) ||| 1,
        (COMMAND_DATA_LEN.toUInt32 <<< 16) ||| 1, 0] do
      out := out.push (encode { p with classOwner := HEARTBEAT_CLASS_OWNER, subIndex })
    let b := encodeHeartbeat (mkHeartbeat n)
    out := out.push (b.extract 0 (SIZE - 1))
    out := out.push (b.push 0)
  return out

/-- The golden seeds put a different number in each 64-bit field, so a swapped pair of offsets shows. -/
def fieldsDistinct (h : IslandHeartbeat) : Bool :=
  [h.owner, h.epoch, h.tick, h.durableTick].eraseDups.length == 4

def main (args : List String) : IO UInt32 := do
  let plant := args.contains "plant"
  let read := if plant then decodeTrustingSubIndex else decodeHeartbeat
  let mut roundtripBad := 0
  let mut layoutBad := 0
  for n in [0:SWEEP] do
    let h := mkHeartbeat n
    if read (encodeHeartbeat h) != some h then roundtripBad := roundtripBad + 1
    if !layoutHolds h then layoutBad := layoutBad + 1
  IO.println s!"heartbeat roundtrip: {SWEEP - roundtripBad}/{SWEEP} decode to the heartbeat encoded"
  IO.println s!"heartbeat layout: {SWEEP - layoutBad}/{SWEEP} zero outside the fields, classOwner and subIndex"
  let others := impostors
  let impostorsRead := (others.filter (fun b => (read b).isSome)).size
  IO.println s!"impostors: {others.size - impostorsRead}/{others.size} other packets refused"
  let sameFields := ((List.range 62).map (· + 2)).filter (fun n => !fieldsDistinct (mkHeartbeat n))
  if !sameFields.isEmpty then IO.println s!"golden seeds with a repeated 64-bit field: {sameFields}"
  if roundtripBad > 0 || layoutBad > 0 || impostorsRead > 0 || !sameFields.isEmpty then
    IO.println s!"heartbeat_check FAIL{if plant then " (planted: a decoder that trusts subIndex alone)" else ""}"
    return 1
  IO.println "heartbeat_check: PASS"
  return 0
