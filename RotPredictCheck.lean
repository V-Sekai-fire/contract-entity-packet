import EntityPacket.PredictRot
import EntityPacket.PredictRotFloat
open EntityPacket

/-- Radians between the rotations two code triples decode to. -/
def radiansApart (a b : Codes) : Float :=
  let p := decodeRot (codesToInt16 a)
  let q := decodeRot (codesToInt16 b)
  let d := (p.x * q.x + p.y * q.y + p.z * q.z + p.w * q.w).abs
  2.0 * Float.acos (if d > 1.0 then 1.0 else d)

def CODE_RADIANS : Float := PI / 32767.0

def mirror (codes : Codes) : Codes := (codes.1, -codes.2.1, wrapTwistCode (-codes.2.2))

structure FloatDraws where
  state : UInt64

def FloatDraws.next (draws : FloatDraws) : Float × FloatDraws :=
  let state := draws.state * 6364136223846793005 + 1442695040888963407
  ((state >>> 11).toFloat / 9007199254740992.0, ⟨state⟩)

def axisAngle (x y z angle : Float) : Quat :=
  let n := Float.sqrt (x * x + y * y + z * z)
  let k := Float.sin (angle / 2.0) / n
  ⟨x * k, y * k, z * k, Float.cos (angle / 2.0)⟩

/-- `lake exe rot_predict_check` must pass. `lake exe rot_predict_check plant` swaps in the kernel
    whose output codes floor, and must fail on the mirror check. -/
def main (args : List String) : IO UInt32 := do
  let plant := args.contains "plant"
  let predict := if plant then predictRotCodesFloor else predictRotCodes
  let mut fails : Array String := #[]
  -- the CORDIC constants are atan(2^-i) of a turn and the inverse gain, to the nearest unit
  let mut angleBad := 0
  for i in [0:CORDIC_STEPS] do
    let exact := Float.atan (Float.pow 2.0 (-(Float.ofNat i))) * Float.pow 2.0 42.0 / (2.0 * PI)
    if (Float.ofInt CORDIC_ANGLES[i]! - exact).abs > 0.5001 then angleBad := angleBad + 1
  if angleBad > 0 then fails := fails.push s!"CORDIC angles: {angleBad} entries off"
  let mut gain := 1.0
  for i in [0:CORDIC_STEPS] do gain := gain * Float.sqrt (1.0 + Float.pow 4.0 (-(Float.ofNat i)))
  if (Float.ofInt CORDIC_GAIN_INVERSE - Float.pow 2.0 40.0 / gain).abs > 0.51 then
    fails := fails.push s!"CORDIC gain inverse {CORDIC_GAIN_INVERSE} is not 2^40 / {gain}"
  -- cos, sin and atan2 against Float, in units of 2^-40 and of the angle
  let mut trigWorst : Float := 0.0
  let mut atanWorst : Float := 0.0
  for k in [0:4096] do
    let angle : Int := (Int.ofNat k - 2048) * (ROT_TURN / 1024) + Int.ofNat (k * 7919)
    let radians := Float.ofInt angle * 2.0 * PI / Float.ofInt ROT_TURN
    let (c, s) := cordicCosSin angle
    let one := Float.ofInt ROT_ONE
    trigWorst := max trigWorst (max (Float.ofInt c - Float.cos radians * one).abs (Float.ofInt s - Float.sin radians * one).abs)
    let wrapped := Float.atan2 (Float.sin radians) (Float.cos radians) * Float.ofInt ROT_TURN / (2.0 * PI)
    atanWorst := max atanWorst (Float.ofInt (cordicAtan2 s c) - wrapped).abs
  IO.println s!"CORDIC: cos and sin within {trigWorst} of 2^-40, atan2 within {atanWorst} angle units"
  if trigWorst > 64.0 then fails := fails.push s!"cos and sin off by {trigWorst} units of 2^-40"
  if atanWorst > 64.0 then fails := fails.push s!"atan2 off by {atanWorst} angle units"
  -- codes survive a trip through the quaternion, short of a half-turn swing
  let mut tripBad := 0
  for sx in [0:65] do
    for sz in [0:65] do
      for tw in [0:9] do
        let codes : Codes := ((Int.ofNat sx - 32) * 724, (Int.ofNat sz - 32) * 724 + 3, (Int.ofNat tw - 4) * 8191 + 1)
        if codes.1 * codes.1 + codes.2.1 * codes.2.1 < 32766 * 32766 && codesOfQuat (quatOfCodeTriple codes) != codes then
          tripBad := tripBad + 1
  if tripBad > 0 then fails := fails.push s!"code round trip: {tripBad} codes change"
  let cases := rotPredictCases 4096
  -- no lag, or s0 alone, is s0
  let mut holdBad := 0
  for c in cases do
    if predict c.s3 c.s2 c.s1 c.s0 c.d3 c.d2 c.d1 0 != c.s0 then holdBad := holdBad + 1
    if predict c.s3 c.s2 c.s1 c.s0 c.d3 c.d2 0 c.lag != c.s0 then holdBad := holdBad + 1
  if holdBad > 0 then fails := fails.push s!"no lag or no spacing: {holdBad} predictions are not s0"
  -- a body at rest stays where it is
  let mut restBad := 0
  for c in cases do
    let s := c.s1
    if s.1 * s.1 + s.2.1 * s.2.1 < 32766 * 32766 && predict s s s s 3 5 2 c.lag != s then restBad := restBad + 1
  if restBad > 0 then fails := fails.push s!"at rest: {restBad} predictions move"
  -- a constant rate about one axis is a straight line in codes, and the prediction stays on it
  let mut lineBad := 0
  for lag in [1:65] do
    for rate in ([-300, -37, -1, 1, 5, 37, 300] : List Int) do
      let lag := Int.ofNat lag
      let ticks : List Int := [0, 3, 8, 10]
      let target := 10 + lag
      let twistAt (t : Int) : Codes := (0, 0, wrapTwistCode (1000 + rate * t))
      let swingXAt (t : Int) : Codes := (Int.tdiv rate 4 * t - 9000, 0, 0)
      let swingZAt (t : Int) : Codes := (0, 7000 + Int.tdiv rate 4 * t, 0)
      let diagonalAt (t : Int) : Codes := (5000 + Int.tdiv rate 4 * t, 5000 + Int.tdiv rate 4 * t, 0)
      for sampleAt in [twistAt, swingXAt, swingZAt, diagonalAt] do
        match ticks.map sampleAt with
        | [a, b, c, d] => if predict a b c d 3 5 2 lag != sampleAt target then lineBad := lineBad + 1
        | _ => pure ()
  if lineBad > 0 then fails := fails.push s!"constant rate: {lineBad} predictions leave the line"
  -- mirroring every sample in the XY plane mirrors the prediction
  let mut mirrorBad := 0
  for c in cases do
    let got := predict (mirror c.s3) (mirror c.s2) (mirror c.s1) (mirror c.s0) c.d3 c.d2 c.d1 c.lag
    if got != mirror (predict c.s3 c.s2 c.s1 c.s0 c.d3 c.d2 c.d1 c.lag) then mirrorBad := mirrorBad + 1
  if mirrorBad > 0 then fails := fails.push s!"mirror: {mirrorBad} of {cases.size} predictions are not mirrored"
  -- distance from Godot's Float makima, on smooth spins at uneven spacings
  let mut draws : FloatDraws := ⟨0x2545F4914F6CDD1D⟩
  let mut worst : Float := 0.0
  let mut compared := 0
  for n in [0:2000] do
    let mut values : Array Float := #[]
    for _ in [0:14] do
      let (value, next) := draws.next
      values := values.push value
      draws := next
    let start := Quat.normalize ⟨values[0]! - 0.5, values[1]! - 0.5, values[2]! - 0.5, values[3]! - 0.5⟩
    let rate := if values[7]! < 0.2 then values[8]! * 0.002 else values[8]! * 0.05
    let change := (values[9]! - 0.5) * 0.002
    let pose (t : Float) : Quat := Quat.mul start (axisAngle (values[4]! - 0.5) (values[5]! - 0.5) (values[6]! - 0.5) (rate * t + change * t * t / 2.0))
    let gap (value : Float) : Nat := 1 + (value * 16.0).toUInt64.toNat
    let (d3, d2, d1) := match n % 5 with
      | 0 => (0, 0, gap values[12]!)
      | 1 => (0, gap values[11]!, gap values[12]!)
      | _ => (gap values[10]!, gap values[11]!, gap values[12]!)
    let codesAt (t : Nat) : Codes := codesOfInt16 (encodeRot (pose (Float.ofNat t)))
    let s0 := codesAt (d1 + d2 + d3)
    let s1 := codesAt (d2 + d3)
    let s2 := if d2 == 0 then s1 else codesAt d3
    let s3 := if d3 == 0 then s2 else codesAt 0
    for lag in ([1, 2, 4, 6, 16] : List Nat) do
      let integer := predict s3 s2 s1 s0 d3 d2 d1 lag
      let reference := predictRotFloat s3 s2 s1 s0 d3 d2 d1 lag
      worst := max worst (radiansApart integer reference / CODE_RADIANS)
      compared := compared + 1
  IO.println s!"max angle between the integer and the Float prediction: {worst} codes over {compared} predictions"
  if worst > 2.0 then fails := fails.push s!"Float distance {worst} codes exceeds 2"
  if fails.isEmpty then
    IO.println "rot_predict_check: PASS"
    return 0
  for f in fails do IO.println s!"rot_predict_check FAIL {f}"
  return 1
