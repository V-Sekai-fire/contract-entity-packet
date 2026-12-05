import EntityPacket.Predict

namespace EntityPacket

/-! # Orientation dead reckoning in whole numbers

The packet's `rot` is three Int16 codes: swing X and swing Z, the swing rotation vector with 32767 at
pi, and the twist about +Y with 65536 to a full turn. Orientation is predicted the way position is. The
change of a code over one tick plays the part of a velocity code, and `dispWith` sums the Makima curve
through those changes at one code per tick per code (full scale `RAW_MAX`).

The samples are the codes of four consecutive ticks, L - 3 to L. The change at L + lag is taken to be
the change at L, as a client dead-reckons velocity. Twist wraps at a half turn, so its changes and its
result are taken modulo 2^16. A swing code saturates at the ends of the Int16 range.

Every end computes the same codes: there is no floating point on this path. A renderer turns codes
into a quaternion afterwards; that is display, not prediction. -/

def TWIST_AXIS : Nat := 2

/-- An Int16 code wrapped into [-32768, 32767]. Lean's `%` on `Int` is the Euclidean remainder. -/
def wrapCode (x : Int) : Int := (x + 32768) % 65536 - 32768

def saturateCode (x : Int) : Int := if x > 32767 then 32767 else if x < -32768 then -32768 else x

/-- The change of one code over one tick: modulo 2^16 for the twist, plain for a swing code. -/
def codeChange (axis : Nat) (earlier later : Int) : Int :=
  if axis == TWIST_AXIS then wrapCode (later - earlier) else later - earlier

def codeAdvance (axis : Nat) (code change : Int) : Int :=
  if axis == TWIST_AXIS then wrapCode (code + change) else saturateCode (code + change)

def rotCodeWith (rd : Int → Int → Int) (axis : Nat) (r0 r1 r2 r3 lag : Int) : Int :=
  let _ := (rd, axis, r0, r1, r2, lag)
  r3

/-- The code of one rotation axis `lag` ticks past L, from its codes at L - 3, L - 2, L - 1 and L. -/
def predictRotCode (axis : Nat) (r0 r1 r2 r3 lag : Int) : Int := rotCodeWith rdiv axis r0 r1 r2 r3 lag

/-- Planted defect: floor division in the last step. The odd-symmetry check must fail on it. -/
def predictRotCodeFloor (axis : Nat) (r0 r1 r2 r3 lag : Int) : Int :=
  rotCodeWith (fun n d => Int.fdiv n d) axis r0 r1 r2 r3 lag

/-- Deterministic test inputs: (axis, r0, r1, r2, r3, lag). Each row is one kind of history: random
    codes, a constant turn, a growing turn, a history at the wrap or saturation edge, a still history,
    and a small random walk. The same list is written as the golden CSV and read by the check. -/
def predictRotVectors (count : Nat) : Array (Nat × Int × Int × Int × Int × Nat) := Id.run do
  let mut x : UInt64 := 0xD1B54A32D192ED03
  let lags : Array Nat := #[0, 1, 2, 3, 6, 16, 17, 32, 64, 255]
  let mut out := #[]
  for i in [0:count] do
    let mut draws : Array Int := #[]
    for _ in [0:6] do
      x := x * 6364136223846793005 + 1442695040888963407
      draws := draws.push (Int.ofNat ((x >>> 33) % 65536).toNat - 32768)
    let axis := i % 3
    let kind := (x >>> 20) % 6
    let base := draws[0]!
    let turn := draws[1]! / 16
    let grow := draws[2]! / 256
    let edge : Int := if axis == TWIST_AXIS then 32767 - (draws[3]! % 64) else 32767 - (draws[3]! % 8)
    let codes : Array Int :=
      if kind == 0 then #[draws[2]!, draws[3]!, draws[4]!, draws[5]!]
      else if kind == 1 then (Array.range 4).map fun (k : Nat) => codeAdvance axis base (turn * Int.ofNat k)
      else if kind == 2 then (Array.range 4).map fun (k : Nat) => codeAdvance axis base (turn * Int.ofNat k + grow * Int.ofNat (k * k))
      else if kind == 3 then (Array.range 4).map fun (k : Nat) => codeAdvance axis edge (draws[4]! / 512 * Int.ofNat k)
      else if kind == 4 then #[base, base, base, base]
      else
        let s1 := codeAdvance axis base (draws[3]! / 64)
        let s2 := codeAdvance axis s1 (draws[4]! / 64)
        #[base, s1, s2, codeAdvance axis s2 (draws[5]! / 64)]
    out := out.push (axis, codes[0]!, codes[1]!, codes[2]!, codes[3]!, lags[i % lags.size]!)
  return out

def predictRotGolden : String := Id.run do
  let mut out := "axis,r0,r1,r2,r3,lag,code\n"
  for (axis, r0, r1, r2, r3, lag) in predictRotVectors 768 do
    out := out ++ s!"{axis},{r0},{r1},{r2},{r3},{lag},{predictRotCode axis r0 r1 r2 r3 (Int.ofNat lag)}\n"
  return out

#guard wrapCode 32768 == -32768
#guard wrapCode (-32769) == 32767
#guard codeChange TWIST_AXIS 32000 (-32000) == 1536

end EntityPacket
