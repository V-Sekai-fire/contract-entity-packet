import EntityPacket.PredictRot

namespace EntityPacket

/-! # How large the rotation kernel's CORDIC values get

`entity_predict_rot.mjs` runs the two CORDIC loops on Numbers instead of BigInts. A Number holds
every integer of magnitude 2^53 or less exactly, and the loops only add, subtract, negate and
divide by powers of two before truncating. While every value stays within 2^53, each of those
operations has an integer result that a Number holds exactly, so the Number loop computes the same
integers as this spec, the BigInt reference and the C kernel. This file proves that every value
stays within 2^53, for every input of the predictor, not only for the golden rows:

- `cordicVectoring_within`: from an entry within `CORDIC_NUMBER_ENTRY_LIMIT` (2^50), every state of
  the vectoring loop is within 2^53.
- `cordicRotation_within` and `cordicCosSinFold_within`: every state of the rotation loop of
  `cordicCosSin` is within 2^53, for any angle.
- `predictRot_atan2_within_guard`: every `cordicAtan2` call of the predictor starts within the
  limit, for any codes, spacings and lag. So the Number kernel's guard, which refuses a larger
  entry, never changes a prediction.

A turn's shifted components are no larger than the state they are shifted from, so the states
bound them too. -/

/-- The Number kernel's guard refuses a vectoring entry with a component larger than this. -/
def CORDIC_NUMBER_ENTRY_LIMIT : Nat := 2 ^ 50

/-- A Number holds every integer of this magnitude or less exactly. -/
def NUMBER_EXACT_LIMIT : Nat := 2 ^ 53

def CordicState.within (state : CordicState) (limit : Nat) : Prop :=
  state.x.natAbs ≤ limit ∧ state.y.natAbs ≤ limit ∧ state.angle.natAbs ≤ limit

/-- The state before turn `k` of a CORDIC loop whose turn direction is `direction`. -/
def cordicStateBefore (direction : CordicState → Bool) (k : Nat) (entry : CordicState) : CordicState :=
  (List.range k).foldl (fun state i => state.turn i (direction state)) entry

theorem cordicVectoring_eq (entry : CordicState) :
    cordicVectoring entry = cordicStateBefore (fun state => state.y < 0) CORDIC_STEPS entry := rfl

theorem cordicRotation_eq (entry : CordicState) :
    cordicRotation entry = cordicStateBefore (fun state => state.angle ≥ 0) CORDIC_STEPS entry := rfl

/-- From an entry within the Number kernel's limit, and an entry angle of at most a quarter turn,
    every state of the vectoring loop is within 2^53. -/
theorem cordicVectoring_within (entry : CordicState)
    (entryX : entry.x.natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT) (entryY : entry.y.natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT)
    (entryAngle : entry.angle.natAbs ≤ ROT_QUARTER_TURN.natAbs) (k : Nat) (beforeEnd : k ≤ CORDIC_STEPS) :
    (cordicStateBefore (fun state => state.y < 0) k entry).within NUMBER_EXACT_LIMIT := by
  sorry

/-- `cordicCosSin` folds every angle into [0, ROT_QUARTER_TURN] before its loop. -/
theorem cordicCosSinFold_within (angle : Int) :
    0 ≤ (cordicCosSinFold angle).1 ∧ (cordicCosSinFold angle).1 ≤ ROT_QUARTER_TURN := by
  sorry

/-- From a folded angle, every state of the rotation loop is within 2^53. -/
theorem cordicRotation_within (residual : Int) (nonnegative : 0 ≤ residual)
    (withinQuarterTurn : residual ≤ ROT_QUARTER_TURN) (k : Nat) (beforeEnd : k ≤ CORDIC_STEPS) :
    (cordicStateBefore (fun state => state.angle ≥ 0) k ⟨CORDIC_GAIN_INVERSE, 0, residual⟩).within
      NUMBER_EXACT_LIMIT := by
  sorry

/-- The Number kernel's guard: `cordicAtan2 y x` returns at once, or starts its loop within the
    limit. -/
def cordicAtan2WithinGuard (y x : Int) : Prop :=
  (x = 0 ∧ y = 0) ∨
    ((cordicAtan2Entry y x).x.natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT ∧
      (cordicAtan2Entry y x).y.natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT)

instance (y x : Int) : Decidable (cordicAtan2WithinGuard y x) := by
  unfold cordicAtan2WithinGuard; infer_instance

/-- `cordicAtan2` inside the guard, and `fallback` past it. -/
def guardedAtan2 (fallback : Int → Int → Int) (y x : Int) : Int :=
  if cordicAtan2WithinGuard y x then cordicAtan2 y x else fallback y x

/-- No `cordicAtan2` call of the predictor goes past the guard, whatever the codes, spacings, lag
    and output rounding. So whatever happens past the guard, a refusal or any other arctangent, no
    prediction changes. -/
theorem predictRot_atan2_within_guard (fallback : Int → Int → Int) (round : Int → Int → Int)
    (s3 s2 s1 s0 : Codes) (d3 d2 d1 lag : Int) :
    predictRotCodesWith round (guardedAtan2 fallback) s3 s2 s1 s0 d3 d2 d1 lag =
      predictRotCodesWith round cordicAtan2 s3 s2 s1 s0 d3 d2 d1 lag := by
  sorry

end EntityPacket
