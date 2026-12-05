import EntityPacket.Codec

namespace EntityPacket

/-! # Godot's spherical makima in `Float`

The reference `PredictRot.lean` is measured against, never part of the wire. It follows Godot's
`Animation::spherical_makima_interpolate_in_time` and the scalar `makima_interpolate_in_time`,
`makima_tangent` and `akima_extrapolate` it calls (scene/resources/animation.cpp), with the
`Quaternion` helpers `log`, `exp`, `slerp` and `get_nearest_log` (core/math/quaternion.cpp),
`CMP_EPSILON` branches included. Codes go in and come out through `decodeRot` and `encodeRot`. -/

namespace GodotFloat

def CMP_EPSILON : Float := 1e-5

def dot (a b : Quat) : Float := a.x * b.x + a.y * b.y + a.z * b.z + a.w * b.w

def scale (q : Quat) (k : Float) : Quat := ⟨q.x * k, q.y * k, q.z * k, q.w * k⟩

/-- `Quaternion::log`: `(axis * angle, 0)`, or `2 * xyz` when `|w|` is within `CMP_EPSILON` of 1. -/
def log (q : Quat) : Quat :=
  if q.w.abs > 1.0 - CMP_EPSILON then ⟨q.x * 2.0, q.y * 2.0, q.z * 2.0, 0.0⟩ else
    let k := 2.0 * Float.acos q.w / Float.sqrt (1.0 - q.w * q.w)
    ⟨q.x * k, q.y * k, q.z * k, 0.0⟩

/-- `Quaternion::exp` of a rotation vector. -/
def exp (v : Quat) : Quat :=
  let theta := Float.sqrt (v.x * v.x + v.y * v.y + v.z * v.z)
  if theta < CMP_EPSILON then Quat.identity else
    let k := Float.sin (theta / 2.0) / theta
    ⟨v.x * k, v.y * k, v.z * k, Float.cos (theta / 2.0)⟩

/-- `Quaternion::get_nearest_log`: the log shifted by whole 4 pi phases to the one nearest the
    neighbor. -/
def nearestLog (q neighbor : Quat) : Quat :=
  let phase := 4.0 * PI
  let axisLength := Float.sqrt (q.x * q.x + q.y * q.y + q.z * q.z)
  let angle := 2.0 * Float.atan2 axisLength q.w
  let (ax, ay, az) :=
    if axisLength < CMP_EPSILON then
      let n := Float.sqrt (neighbor.x * neighbor.x + neighbor.y * neighbor.y + neighbor.z * neighbor.z)
      let n := if n == 0.0 then 1.0 else n
      (neighbor.x / n, neighbor.y / n, neighbor.z / n)
    else (q.x / axisLength, q.y / axisLength, q.z / axisLength)
  let phases := Float.round ((neighbor.x * ax + neighbor.y * ay + neighbor.z * az - angle) / phase)
  let m := angle + phases * phase
  ⟨ax * m, ay * m, az * m, 0.0⟩

/-- `Quaternion::slerp`, which extrapolates for weights outside [0, 1]. -/
def slerp (a b : Quat) (weight : Float) : Quat :=
  let cosom := dot a b
  let (cosom, target) := if cosom < 0.0 then (-cosom, b.neg) else (cosom, b)
  let (s0, s1) :=
    if 1.0 - cosom > CMP_EPSILON then
      let omega := Float.acos cosom
      let sinom := Float.sin omega
      (Float.sin ((1.0 - weight) * omega) / sinom, Float.sin (weight * omega) / sinom)
    else (1.0 - weight, weight)
  ⟨s0 * a.x + s1 * target.x, s0 * a.y + s1 * target.y, s0 * a.z + s1 * target.z, s0 * a.w + s1 * target.w⟩

def akimaExtrapolate (edge edgeNext : Float) : Float := 2.0 * edge - edgeNext

def makimaTangent (p0 p1 p2 p3 : Float) : Float :=
  let w1 := (p3 - p2).abs + (p3 + p2).abs * 0.5
  let w2 := (p1 - p0).abs + (p1 + p0).abs * 0.5
  if w1 + w2 == 0.0 then (p1 + p2) * 0.5 else (w1 * p1 + w2 * p2) / (w1 + w2)

def makimaInterpolateInTime (fromValue toValue pre post prePre postPost weight toT preT postT prePreT postPostT : Float) : Float :=
  let toCoincident := toT == 0.0
  let preCoincident := preT == 0.0
  let postCoincident := postT - toT == 0.0
  let prePreCoincident := preT - prePreT == 0.0
  let postPostCoincident := postPostT - postT == 0.0
  let slopeFrom := if toCoincident then 0.0 else (toValue - fromValue) / toT
  let slopePre := if preCoincident then 0.0 else (fromValue - pre) / -preT
  let slopePost := if postCoincident then 0.0 else (post - toValue) / (postT - toT)
  let slopePre := if preCoincident then (if postCoincident then slopeFrom else akimaExtrapolate slopeFrom slopePost) else slopePre
  let slopePost := if postCoincident then (if preCoincident then slopeFrom else akimaExtrapolate slopeFrom slopePre) else slopePost
  let slopePrePre := if prePreCoincident then akimaExtrapolate slopePre slopeFrom else (pre - prePre) / (preT - prePreT)
  let slopePostPost := if postPostCoincident then akimaExtrapolate slopePost slopeFrom else (postPost - post) / (postPostT - postT)
  let tangentFrom := makimaTangent slopePrePre slopePre slopeFrom slopePost
  let tangentTo := makimaTangent slopePre slopeFrom slopePost slopePostPost
  let s2 := weight * weight
  let s3 := s2 * weight
  (2.0 * s3 - 3.0 * s2 + 1.0) * fromValue + (s3 - 2.0 * s2 + weight) * toT * tangentFrom
    + (-2.0 * s3 + 3.0 * s2) * toValue + (s3 - s2) * toT * tangentTo

/-- `Basis(q).get_rotation_quaternion()`. -/
def rotationQuat (q : Quat) : Quat := (Basis.ofQuat q).toQuat

def sphericalMakimaInterpolateInTime (pFrom pTo pPre pPost pPrePre pPostPost : Quat) (weight toT preT postT prePreT postPostT : Float) : Quat :=
  let fromQ := rotationQuat pFrom
  let preQ := rotationQuat pPre
  let toQ := rotationQuat pTo
  let postQ := rotationQuat pPost
  let prePreQ := rotationQuat pPrePre
  let postPostQ := rotationQuat pPostPost
  -- flip to the shortest path, inner to outer
  let flip1 := dot fromQ preQ < 0.0
  let preQ := if flip1 then preQ.neg else preQ
  let flip0 := if flip1 then dot preQ prePreQ <= 0.0 else dot preQ prePreQ < 0.0
  let prePreQ := if flip0 then prePreQ.neg else prePreQ
  let flip2 := dot fromQ toQ < 0.0
  let toQ := if flip2 then toQ.neg else toQ
  let flip3 := if flip2 then dot toQ postQ <= 0.0 else dot toQ postQ < 0.0
  let postQ := if flip3 then postQ.neg else postQ
  let flip4 := if flip3 then dot postQ postPostQ <= 0.0 else dot postQ postPostQ < 0.0
  let postPostQ := if flip4 then postPostQ.neg else postPostQ
  let blendQ := Quat.normalize (slerp fromQ toQ weight)
  let inverse := blendQ.conj
  let lnFrom := log (Quat.mul inverse fromQ)
  let lnTo := log (Quat.mul inverse toQ)
  let lnPre := log (Quat.mul inverse preQ)
  let lnPost := log (Quat.mul inverse postQ)
  let lnPrePre := nearestLog (Quat.mul inverse prePreQ) lnPre
  let lnPostPost := nearestLog (Quat.mul inverse postPostQ) lnPost
  let along (pick : Quat → Float) :=
    makimaInterpolateInTime (pick lnFrom) (pick lnTo) (pick lnPre) (pick lnPost) (pick lnPrePre) (pick lnPostPost)
      weight toT preT postT prePreT postPostT
  Quat.mul blendQ (exp ⟨along (·.x), along (·.y), along (·.z), 0.0⟩)

end GodotFloat

def codesToInt16 (codes : Int × Int × Int) : Int16 × Int16 × Int16 :=
  (Int16.ofInt codes.1, Int16.ofInt codes.2.1, Int16.ofInt codes.2.2)

def codesOfInt16 (codes : Int16 × Int16 × Int16) : Int × Int × Int :=
  (codes.1.toInt, codes.2.1.toInt, codes.2.2.toInt)

/-- The Float prediction `lag` ticks after s0, with the same samples and spacings as
    `predictRotCodes`; `d1` must be positive. -/
def predictRotFloat (s3 s2 s1 s0 : Int × Int × Int) (d3 d2 d1 lag : Nat) : Int × Int × Int :=
  let q (codes : Int × Int × Int) := decodeRot (codesToInt16 codes)
  let spacing := Float.ofNat d1
  let rotation := GodotFloat.sphericalMakimaInterpolateInTime (q s1) (q s0) (q s2) (q s0) (q s3) (q s0)
    (1.0 + Float.ofNat lag / spacing) spacing (-(Float.ofNat d2)) spacing (-(Float.ofNat (d2 + d3))) spacing
  codesOfInt16 (encodeRot (Quat.normalize rotation))

end EntityPacket
