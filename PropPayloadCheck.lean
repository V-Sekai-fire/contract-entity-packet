import EntityPacket.PropPayload
open EntityPacket

/-- The prop payload's properties on a deterministic sweep. The controls are readers with one planted
    defect each. `prop_payload_check plant` runs the same properties against a reader that never
    reads the class byte, and `prop_payload_check plant-reserved` against one that refuses a set
    reserved byte. Each must fail, or the properties prove nothing. -/

def SWEEP : Nat := 50000

/-- Planted defect: no class check. Any class's bytes 62-75 read as a prop's angular velocity and
    tick, a command's data included. -/
def readIgnoringClass (b : Bytes) : Option PropPayload :=
  if b.size == SIZE then some (readPropFields b) else none

/-- Every reserved payload byte set. A later field may use them, so receivers ignore them. -/
def withReservedSet (b : Bytes) : Bytes :=
  (List.range PROP_RESERVED_LEN).foldl (fun acc i => acc.set! (PROP_OFF_RESERVED + i) 0xFF) b

/-- Planted defect: a set reserved byte refuses the packet. -/
def readRefusingReserved (b : Bytes) : Option PropPayload :=
  if (List.range PROP_RESERVED_LEN).any (fun i => b[PROP_OFF_RESERVED + i]! != 0) then none
  else readPropPayload b

/-- Outside the two fields, the prop packet is the same packet with no payload: the reserved payload
    bytes are zero and no byte outside the payload moved. -/
def layoutHolds (n : Nat) : Bool :=
  let p := mk n
  let without := encode { p with
    classOwner := (Class.prop.toByte.toUInt32 <<< 24) ||| (p.classOwner &&& 0xFFFFFF)
    payload := #[] }
  let b := propPacket n
  b.size == SIZE && (List.range SIZE).all (fun i =>
    (PROP_OFF_ANG_VEL ≤ i && i < PROP_OFF_RESERVED) || b[i]! == without[i]!)

/-- Packets that must not read as a prop: each golden prop packet under every other class byte, and
    one byte short and one byte long. -/
def impostors : Array Bytes := Id.run do
  let mut out : Array Bytes := #[]
  for n in [0:64] do
    let b := propPacket n
    for c in [0:256] do
      if c != Class.prop.toByte.toNat then
        out := out.push (b.set! (OFF_CLASS_OWNER + 3) (UInt8.ofNat c))
    out := out.push (b.extract 0 (SIZE - 1))
    out := out.push (b.push 0)
  return out

/-- The golden seeds put a different code on each axis, so a swapped pair of offsets shows. -/
def codesDistinct (p : PropPayload) : Bool :=
  [p.angVel.1, p.angVel.2.1, p.angVel.2.2].eraseDups.length == 3

def main (args : List String) : IO UInt32 := do
  let planted : Option String :=
    if args.contains "plant" then some "a reader that skips the class byte"
    else if args.contains "plant-reserved" then some "a reader that refuses a set reserved byte"
    else none
  let read :=
    if args.contains "plant" then readIgnoringClass
    else if args.contains "plant-reserved" then readRefusingReserved
    else readPropPayload
  let mut roundtripBad := 0
  let mut reservedBad := 0
  let mut layoutBad := 0
  for n in [0:SWEEP] do
    if read (propPacket n) != some (mkPropPayload n) then roundtripBad := roundtripBad + 1
    if read (withReservedSet (propPacket n)) != some (mkPropPayload n) then reservedBad := reservedBad + 1
    if !layoutHolds n then layoutBad := layoutBad + 1
  IO.println s!"prop payload roundtrip: {SWEEP - roundtripBad}/{SWEEP} read back the payload written"
  IO.println s!"prop payload reserved: {SWEEP - reservedBad}/{SWEEP} read the same with every reserved byte set"
  IO.println s!"prop payload layout: {SWEEP - layoutBad}/{SWEEP} zero in the reserved bytes, nothing else moved"
  let others := impostors
  let impostorsRead := (others.filter (fun b => (read b).isSome)).size
  IO.println s!"impostors: {others.size - impostorsRead}/{others.size} other packets refused"
  let sameCodes := ((List.range 62).map (· + 2)).filter (fun n => !codesDistinct (mkPropPayload n))
  if !sameCodes.isEmpty then IO.println s!"golden seeds with a repeated angular velocity code: {sameCodes}"
  if roundtripBad > 0 || reservedBad > 0 || layoutBad > 0 || impostorsRead > 0 || !sameCodes.isEmpty then
    IO.println s!"prop_payload_check FAIL{match planted with | some defect => s!" (planted: {defect})" | none => ""}"
    return 1
  IO.println "prop_payload_check: PASS"
  return 0
