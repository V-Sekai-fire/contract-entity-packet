import EntityPacket.Predict

namespace EntityPacket

/-! # Spherical makima rotation prediction in whole numbers

A decoder that holds the newest four orientation samples of a body, as `rot` codes, and the ticks
between them predicts the orientation `lag` ticks after the newest. Both ends of a hold must
compute the same codes, so this is integer arithmetic with every rounding written down, as
`Predict.lean` is for positions.

The curve is Godot's `Animation::spherical_makima_interpolate_in_time`: the modified Akima spline
on the quaternion sphere through the samples s3, s2, s1 and s0, taken at ticks t3 < t2 < t1 < t0.
The active segment runs from s1 to s0. The two samples after s0 do not exist, so they coincide
with s0 and take Akima's edge rule. A spacing of 0 marks a sample that does not exist yet: the
sample coincides with the one after it, as in Godot's coincident branches.

Three changes from Godot's float code. None of them moves the curve:
- A quaternion's log is the half-angle vector `axis * atan2(|v|, w)`. Godot's `log` returns twice
  that. The makima is linear in its values, so the rotation is the same, `exp` needs no halving,
  and the nearest-log phase is one turn instead of two.
- The blend point is `from * exp(weight * log(conj(from) * to))`. That is Godot's slerp at every
  weight, without the division by `sin(omega)`.
- Godot's `CMP_EPSILON` branches are left out. They guard float `acos` and division, and CORDIC
  `atan2` is exact near zero. The branch in Godot's `log` also fires near `w = -1`, where it
  returns the log of the inverse rotation.

Units:
- a quaternion component is fixed point with 40 fraction bits, so `ROT_ONE` is 1;
- an angle is binary, `ROT_TURN` per turn;
- logs and slopes are half-angle vectors in those angle units, and slopes are per tick.

Rounding: every division truncates toward zero (`Int.tdiv`, C `/`, BigInt `/`), except three that
round half away from zero (`rdiv`): the angle of a swing, the log-space value at the predicted
tick, and the output codes. The nearest-log phase rounds the same way.

Every intermediate fits in 128 bits. CORDIC values stay under 2^43, a product of two components
under 2^82, and the log-space value is clamped to `ROT_LOG_LIMIT` before its norm is squared. -/

def ROT_ONE : Int := 2 ^ 40
def ROT_TURN : Int := 2 ^ 42
def ROT_HALF_TURN : Int := ROT_TURN / 2
def ROT_QUARTER_TURN : Int := ROT_TURN / 4

/-- A twist code is 65536 per turn, so half its angle is `ROT_TURN / 131072` units per code. -/
def TWIST_HALF_ANGLE_PER_CODE : Int := ROT_TURN / 131072
def SWING_CODE_MAX : Int := 32767

/-- Spacings and the lag are clamped to this many ticks: the length of a hold lease. -/
def ROT_TICKS_MAX : Int := 64

/-- The log-space value is clamped to this before `exp` squares it. Real motion stays far below
    it: `ROT_LOG_LIMIT` is 2^14 turns. -/
def ROT_LOG_LIMIT : Int := 2 ^ 56

def CORDIC_STEPS : Nat := 41

/-- CORDIC scales its inputs up to this many bits, so a short vector keeps its precision. -/
def CORDIC_INPUT_BITS : Nat := 41

/-! ## The CORDIC constants

They are computed here from exact integer series, not typed in. The emitters print them as
literals into the C header and the JS module. -/

def SERIES_BITS : Nat := 200

/-- `atan(1 / n) * 2^SERIES_BITS` by its alternating series, truncated; `n ≥ 2`. -/
def atanInverseScaled (n : Int) : Int := Id.run do
  let mut power := Int.tdiv (2 ^ SERIES_BITS) n
  let mut sum : Int := 0
  let mut k : Int := 0
  for _ in [0:SERIES_BITS] do
    if power == 0 then break
    let term := Int.tdiv power (2 * k + 1)
    sum := if k % 2 == 0 then sum + term else sum - term
    power := Int.tdiv power (n * n)
    k := k + 1
  return sum

/-- `pi * 2^SERIES_BITS` by Machin's formula. -/
def piScaled : Int := 16 * atanInverseScaled 5 - 4 * atanInverseScaled 239

/-- `atan(2^-i)` in angle units, rounded. -/
def cordicAngle (i : Nat) : Int :=
  let atanScaled := if i == 0 then piScaled / 4 else atanInverseScaled (2 ^ i)
  rdiv (atanScaled * ROT_TURN) (2 * piScaled)

def CORDIC_ANGLES : Array Int := (List.range CORDIC_STEPS).toArray.map cordicAngle

/-- The floor of the square root of `n`, and 0 for a negative `n`. Newton's method from above. -/
def isqrt (n : Int) : Int := Id.run do
  if n < 2 then return (if n < 0 then 0 else n)
  let target := n.toNat
  let mut root : Nat := 2 ^ (Nat.log2 target / 2 + 1)
  for _ in [0:256] do
    let next := (root + target / root) / 2
    if next >= root then break
    root := next
  return root

/-- `1 / K` in Q40, rounded, where `K` is the gain of `CORDIC_STEPS` rotations:
    the product of `sqrt(1 + 4^-i)`. -/
def CORDIC_GAIN_INVERSE : Int :=
  let numerator := (List.range CORDIC_STEPS).foldl (fun product i => product * (4 ^ i + 1 : Int)) 1
  let denominator := (List.range CORDIC_STEPS).foldl (fun product i => product * (4 ^ i : Int)) 1
  rdiv (isqrt (Int.tdiv (denominator * 2 ^ (2 * 40 + 64)) numerator)) (2 ^ 32)

/-! ## CORDIC -/

def bitLength (x : Int) : Nat := if x == 0 then 0 else Nat.log2 x.natAbs + 1

/-- The angle of the vector `(x, y)` in angle units, in [-ROT_HALF_TURN, ROT_HALF_TURN]. Vectoring
    mode runs on `|y|` and the sign is put back, so the result is odd in `y`. -/
def cordicAtan2 (y x : Int) : Int := Id.run do
  if x == 0 && y == 0 then return 0
  let scale : Int := 2 ^ (CORDIC_INPUT_BITS - bitLength (max x.natAbs y.natAbs))
  let mut vectorX := x * scale
  let mut vectorY := (if y < 0 then -y else y) * scale
  let mut angle : Int := 0
  if vectorX < 0 then
    let turned := vectorX
    vectorX := vectorY
    vectorY := -turned
    angle := ROT_QUARTER_TURN
  for i in [0:CORDIC_STEPS] do
    let stepX := Int.tdiv vectorX (2 ^ i)
    let stepY := Int.tdiv vectorY (2 ^ i)
    if vectorY < 0 then
      vectorX := vectorX - stepY
      vectorY := vectorY + stepX
      angle := angle - CORDIC_ANGLES[i]!
    else
      vectorX := vectorX + stepY
      vectorY := vectorY - stepX
      angle := angle + CORDIC_ANGLES[i]!
  return if y < 0 then -angle else angle

/-- `(cos, sin)` of an angle in angle units, in Q40. Rotation mode runs on the angle folded into
    a quarter turn, so the sine is odd and the cosine even. -/
def cordicCosSin (angle : Int) : Int × Int := Id.run do
  let reduced := angle % ROT_TURN
  let signed := if reduced > ROT_HALF_TURN then reduced - ROT_TURN else reduced
  let magnitude := if signed < 0 then -signed else signed
  let mut vectorX := CORDIC_GAIN_INVERSE
  let mut vectorY : Int := 0
  let mut residual := if magnitude > ROT_QUARTER_TURN then ROT_HALF_TURN - magnitude else magnitude
  for i in [0:CORDIC_STEPS] do
    let stepX := Int.tdiv vectorX (2 ^ i)
    let stepY := Int.tdiv vectorY (2 ^ i)
    if residual >= 0 then
      vectorX := vectorX - stepY
      vectorY := vectorY + stepX
      residual := residual - CORDIC_ANGLES[i]!
    else
      vectorX := vectorX + stepY
      vectorY := vectorY - stepX
      residual := residual + CORDIC_ANGLES[i]!
  return (if magnitude > ROT_QUARTER_TURN then -vectorX else vectorX, if signed < 0 then -vectorY else vectorY)

/-! ## Quaternions and logs in fixed point -/

structure FixedQuat where
  x : Int
  y : Int
  z : Int
  w : Int
  deriving Repr, BEq

structure LogVector where
  x : Int
  y : Int
  z : Int
  deriving Repr, BEq

namespace FixedQuat

def identity : FixedQuat := ⟨0, 0, 0, ROT_ONE⟩
def conj (q : FixedQuat) : FixedQuat := ⟨-q.x, -q.y, -q.z, q.w⟩
def neg (q : FixedQuat) : FixedQuat := ⟨-q.x, -q.y, -q.z, -q.w⟩
def dot (a b : FixedQuat) : Int := a.x * b.x + a.y * b.y + a.z * b.z + a.w * b.w

/-- `mul a b` applies `b` first, as Godot's `a * b`. Each component is truncated back to Q40. -/
def mul (a b : FixedQuat) : FixedQuat :=
  ⟨Int.tdiv (a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y) ROT_ONE,
   Int.tdiv (a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x) ROT_ONE,
   Int.tdiv (a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w) ROT_ONE,
   Int.tdiv (a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z) ROT_ONE⟩

/-- `q`, or `neg q` when that is nearer `reference`: the shortest-path flip. -/
def alignTo (reference q : FixedQuat) : FixedQuat := if dot reference q < 0 then q.neg else q

def vectorLength (q : FixedQuat) : Int := isqrt (q.x * q.x + q.y * q.y + q.z * q.z)

end FixedQuat

def LogVector.length (l : LogVector) : Int := isqrt (l.x * l.x + l.y * l.y + l.z * l.z)

/-- The rotation of three `rot` codes, `swing * twist` as `decodeRot` builds it. -/
def quatOfCodes (swingX swingZ twist : Int) : FixedQuat :=
  let (twistCos, twistSin) := cordicCosSin (twist * TWIST_HALF_ANGLE_PER_CODE)
  let lengthSquared := swingX * swingX + swingZ * swingZ
  let (x, z, w) :=
    if lengthSquared == 0 then (0, 0, ROT_ONE) else
      -- the swing's length in codes, in Q40; half its angle is length / 32767 of a quarter turn
      let length := isqrt (lengthSquared * ROT_ONE * ROT_ONE)
      let (swingCos, swingSin) := cordicCosSin (rdiv (length * ROT_QUARTER_TURN) (SWING_CODE_MAX * ROT_ONE))
      (Int.tdiv (swingSin * swingX * ROT_ONE) length, Int.tdiv (swingSin * swingZ * ROT_ONE) length, swingCos)
  ⟨Int.tdiv (x * twistCos - z * twistSin) ROT_ONE, Int.tdiv (w * twistSin) ROT_ONE,
   Int.tdiv (z * twistCos + x * twistSin) ROT_ONE, Int.tdiv (w * twistCos) ROT_ONE⟩

def wrapTwistCode (code : Int) : Int := (code + 32768) % 65536 - 32768

def clampSwingCode (code : Int) : Int :=
  if code > SWING_CODE_MAX then SWING_CODE_MAX else if code < -SWING_CODE_MAX then -SWING_CODE_MAX else code

/-- The three `rot` codes of a rotation, decomposed as `encodeRot` does: the twist from the Y and
    W components, then the swing that is left, with `w > 0`. At a swing of exactly a half turn
    the twist is 0 and the swing axis is taken with `x > 0`, then `z > 0`. -/
def codesOfQuatWith (round : Int → Int → Int) (q : FixedQuat) : Int × Int × Int :=
  let twist := wrapTwistCode (round (cordicAtan2 q.y q.w) TWIST_HALF_ANGLE_PER_CODE)
  let swingW := isqrt (q.y * q.y + q.w * q.w)
  let swingXZ := isqrt (q.x * q.x + q.z * q.z)
  if swingXZ == 0 then (0, 0, twist) else
    let halfSwing := cordicAtan2 swingXZ swingW
    -- the swing quaternion's X and Z: q's (x, z) turned back by the twist
    let (axisX, axisZ) :=
      if swingW == 0 then
        (if q.x < 0 || (q.x == 0 && q.z < 0) then (-q.x, -q.z) else (q.x, q.z))
      else
        (Int.tdiv (q.x * q.w + q.z * q.y) swingW, Int.tdiv (q.z * q.w - q.x * q.y) swingW)
    let code (axis : Int) := clampSwingCode (round (halfSwing * SWING_CODE_MAX * axis) (ROT_QUARTER_TURN * swingXZ))
    (code axisX, code axisZ, twist)

def codesOfQuat : FixedQuat → Int × Int × Int := codesOfQuatWith rdiv

/-- The half-angle log of a unit quaternion: `axis * atan2(|v|, w)`. -/
def logHalf (q : FixedQuat) : LogVector :=
  let length := q.vectorLength
  if length == 0 then ⟨0, 0, 0⟩ else
    let half := cordicAtan2 length q.w
    ⟨Int.tdiv (q.x * half) length, Int.tdiv (q.y * half) length, Int.tdiv (q.z * half) length⟩

/-- Godot's `get_nearest_log`, in half angles: the log of `q` shifted by whole turns to the one
    nearest `neighbor`. A quaternion with no axis takes the neighbor's. -/
def nearestLogHalf (q : FixedQuat) (neighbor : LogVector) : LogVector :=
  let length := q.vectorLength
  let half := cordicAtan2 length q.w
  let (axis, axisLength) : LogVector × Int :=
    if length == 0 then (neighbor, neighbor.length) else (⟨q.x, q.y, q.z⟩, length)
  if axisLength == 0 then ⟨0, 0, 0⟩ else
    let projection := Int.tdiv (neighbor.x * axis.x + neighbor.y * axis.y + neighbor.z * axis.z) axisLength
    let magnitude := half + rdiv (projection - half) ROT_TURN * ROT_TURN
    ⟨Int.tdiv (axis.x * magnitude) axisLength, Int.tdiv (axis.y * magnitude) axisLength,
     Int.tdiv (axis.z * magnitude) axisLength⟩

def clampLog (value : Int) : Int :=
  if value > ROT_LOG_LIMIT then ROT_LOG_LIMIT else if value < -ROT_LOG_LIMIT then -ROT_LOG_LIMIT else value

/-- The inverse of `logHalf`: `(axis * sin|l|, cos|l|)`. -/
def expHalf (l : LogVector) : FixedQuat :=
  let clamped : LogVector := ⟨clampLog l.x, clampLog l.y, clampLog l.z⟩
  let length := clamped.length
  if length == 0 then FixedQuat.identity else
    let (cosine, sine) := cordicCosSin length
    ⟨Int.tdiv (clamped.x * sine) length, Int.tdiv (clamped.y * sine) length,
     Int.tdiv (clamped.z * sine) length, cosine⟩

/-! ## The makima in log space -/

/-- One axis of the makima value `ahead` ticks after `to`. `spacing`, `gapPre` and `gapPrePre`
    are d1, d2 and d3; a gap of 0 is a coincident sample. Post and post-post coincide with `to`,
    so their slopes are Akima's edge extrapolations. Godot's Hermite at weight
    `s = (spacing + ahead) / spacing` with `toT = spacing`, multiplied through by `spacing^3`. -/
def makimaAxis (spacing gapPre gapPrePre ahead prePre pre fromValue toValue : Int) : Int :=
  let slopeFrom := Int.tdiv (toValue - fromValue) spacing
  let slopePre := if gapPre == 0 then slopeFrom else Int.tdiv (fromValue - pre) gapPre
  let slopePost := 2 * slopeFrom - slopePre
  let slopePrePre := if gapPrePre == 0 then 2 * slopePre - slopeFrom else Int.tdiv (pre - prePre) gapPrePre
  let slopePostPost := 2 * slopePost - slopeFrom
  let tangentFrom := tang slopePrePre slopePre slopeFrom slopePost
  let tangentTo := tang slopePre slopeFrom slopePost slopePostPost
  let d := spacing
  let u := spacing + ahead
  rdiv (d * d * d * fromValue + (-2 * u * u * u + 3 * u * u * d) * (toValue - fromValue)
      + (u * u * u - 2 * u * u * d + u * d * d) * d * tangentFrom + (u * u * u - u * u * d) * d * tangentTo)
    (d * d * d)

def clampTicks (ticks : Int) : Int :=
  if ticks < 0 then 0 else if ticks > ROT_TICKS_MAX then ROT_TICKS_MAX else ticks

abbrev Codes := Int × Int × Int

def quatOfCodeTriple (codes : Codes) : FixedQuat := quatOfCodes codes.1 codes.2.1 codes.2.2

/-- The predicted `rot` codes `lag` ticks after s0. `s0` is the newest sample and `s3` the
    oldest; `d1 = t0 - t1`, `d2 = t1 - t2`, `d3 = t2 - t3`. Spacings and the lag are clamped to
    [0, 64]. With no lag, or with s0 alone (`d1 = 0`), the prediction is s0 unchanged. -/
def predictRotCodesWith (round : Int → Int → Int) (s3 s2 s1 s0 : Codes) (d3 d2 d1 lag : Int) : Codes :=
  let spacing := clampTicks d1
  let ahead := clampTicks lag
  if spacing == 0 || ahead == 0 then s0 else
    let quatFrom := quatOfCodeTriple s1
    let quatPre := quatFrom.alignTo (quatOfCodeTriple s2)
    let quatPrePre := quatPre.alignTo (quatOfCodeTriple s3)
    let quatTo := quatFrom.alignTo (quatOfCodeTriple s0)
    let step := logHalf (quatFrom.conj.mul quatTo)
    let weightTimes (c : Int) := Int.tdiv (c * (spacing + ahead)) spacing
    let blend := quatFrom.mul (expHalf ⟨weightTimes step.x, weightTimes step.y, weightTimes step.z⟩)
    let inverse := blend.conj
    let logFrom := logHalf (inverse.mul quatFrom)
    let logTo := logHalf (inverse.mul quatTo)
    let logPre := logHalf (inverse.mul quatPre)
    let logPrePre := nearestLogHalf (inverse.mul quatPrePre) logPre
    let axis := makimaAxis spacing (clampTicks d2) (clampTicks d3) ahead
    let value : LogVector :=
      ⟨axis logPrePre.x logPre.x logFrom.x logTo.x, axis logPrePre.y logPre.y logFrom.y logTo.y,
       axis logPrePre.z logPre.z logFrom.z logTo.z⟩
    codesOfQuatWith round (blend.mul (expHalf value))

def predictRotCodes : Codes → Codes → Codes → Codes → Int → Int → Int → Int → Codes :=
  predictRotCodesWith rdiv

/-- Planted defect: the output codes floor instead of rounding. The mirror check must fail on it. -/
def predictRotCodesFloor : Codes → Codes → Codes → Codes → Int → Int → Int → Int → Codes :=
  predictRotCodesWith (fun n d => Int.fdiv n d)

/-! ## Golden vectors -/

/-- One golden row: the four samples, the three spacings and the lag. -/
structure RotPredictCase where
  s3 : Codes
  s2 : Codes
  s1 : Codes
  s0 : Codes
  d3 : Int
  d2 : Int
  d1 : Int
  lag : Int

/-- Deterministic test inputs. Smooth histories (codes moving at a constant rate plus a constant
    change of rate, at uneven spacings), the same with missing samples, histories with no
    pattern at all, and the edges of every range. The same list is written as the golden CSV. -/
def rotPredictCases (count : Nat) : Array RotPredictCase := Id.run do
  let mut state : UInt64 := 0xD1B54A32D192ED03
  let mut out : Array RotPredictCase := #[]
  let lags : Array Int := #[1, 2, 3, 6, 16, 30, 64]
  for index in [0:count] do
    let mut draws : Array Int := #[]
    for _ in [0:16] do
      state := state * 6364136223846793005 + 1442695040888963407
      draws := draws.push (Int.ofNat ((state >>> 33) % 65535).toNat - 32767)
    let gap (draw : Int) : Int := draw % 16 + 1
    let lag := lags[index % lags.size]!
    let swing (code : Int) : Int := clampSwingCode code
    match index % 8 with
    | 0 | 1 | 2 | 3 =>
      -- smooth: codes = base + rate * t + change * t * t / 2
      let (d3, d2, d1) := (gap draws[9]!, gap draws[10]!, gap draws[11]!)
      let smoothAt (base rate change t : Int) : Int := base + rate * t + Int.tdiv (change * t * t) 2
      let sample (t : Int) : Codes :=
        (swing (smoothAt (Int.tdiv draws[0]! 2) (Int.tdiv draws[3]! 64) (Int.tdiv draws[6]! 4096) t),
         swing (smoothAt (Int.tdiv draws[1]! 2) (Int.tdiv draws[4]! 64) (Int.tdiv draws[7]! 4096) t),
         wrapTwistCode (smoothAt draws[2]! (Int.tdiv draws[5]! 16) (Int.tdiv draws[8]! 1024) t))
      out := out.push ⟨sample 0, sample d3, sample (d3 + d2), sample (d3 + d2 + d1), d3, d2, d1, lag⟩
    | 4 =>
      -- missing samples after a grab: the oldest ones are copies, at spacing 0
      let first : Codes := (swing (Int.tdiv draws[0]! 2), swing (Int.tdiv draws[1]! 2), draws[2]!)
      let second : Codes := (swing (first.1 + Int.tdiv draws[3]! 64), swing (first.2.1 + Int.tdiv draws[4]! 64),
        wrapTwistCode (first.2.2 + Int.tdiv draws[5]! 16))
      let third : Codes := (swing (second.1 + Int.tdiv draws[3]! 64), swing (second.2.1 + Int.tdiv draws[4]! 64),
        wrapTwistCode (second.2.2 + Int.tdiv draws[5]! 16))
      match index / 8 % 3 with
      | 0 => out := out.push ⟨first, first, first, first, 0, 0, 0, lag⟩
      | 1 => out := out.push ⟨first, first, first, second, 0, 0, gap draws[11]!, lag⟩
      | _ => out := out.push ⟨first, first, second, third, 0, gap draws[10]!, gap draws[11]!, lag⟩
    | 5 | 6 =>
      -- no pattern: any codes, any spacings up to the clamp
      let codes (offset : Nat) : Codes := (swing draws[offset]!, swing draws[offset + 1]!, draws[offset + 2]!)
      out := out.push ⟨codes 0, codes 3, codes 6, codes 9, draws[12]! % 64 + 1, draws[13]! % 64 + 1,
        draws[14]! % 64 + 1, draws[15]! % 64 + 1⟩
    | _ =>
      -- edges: the twist wrap, a swing of a half turn, the identity, and out-of-range ticks
      let edge := index / 8 % 6
      let wrapTwist : Codes := (0, 0, 32760)
      match edge with
      | 0 => out := out.push ⟨(0, 0, 32700), (0, 0, 32740), wrapTwist, (0, 0, -32766), 1, 1, 1, lag⟩
      | 1 => out := out.push ⟨(32000, 0, 0), (32300, 0, 0), (32600, 0, 0), (32767, 0, 0), 1, 1, 1, lag⟩
      | 2 => out := out.push ⟨(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), 1, 1, 1, lag⟩
      | 3 => out := out.push ⟨(100, -200, 300), (110, -210, 320), (120, -220, 340), (130, -230, 360), 1, 1, 1, 0⟩
      | 4 => out := out.push ⟨(100, -200, 300), (110, -210, 320), (120, -220, 340), (130, -230, 360), 200, -5, 70, 999⟩
      | _ => out := out.push ⟨(-32767, 0, -32768), (-32767, 5, -32768), (-32760, 10, 32767), (-32750, 15, 32766), 2, 2, 2, lag⟩
  return out

end EntityPacket
