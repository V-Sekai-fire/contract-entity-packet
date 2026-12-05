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
  limit, for any codes, spacings and lag. Each call is on a quaternion made from CORDIC outputs by
  products, and a product's norm is at most the product of its factors' norms, so every squared
  norm stays under 2^98 and every coordinate under 2^50. So the Number kernel's guard, which
  refuses a larger entry, never changes a prediction.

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

/-! ## One turn, and the loops -/

theorem natAbs_tdiv_two_pow (value : Int) (i : Nat) :
    (Int.tdiv value (2 ^ i)).natAbs = value.natAbs / 2 ^ i := by
  rw [Int.natAbs_tdiv]
  congr 1

/-- A turn moves each component by at most the other one shifted. -/
theorem turn_natAbs (state : CordicState) (i : Nat) (counterclockwise : Bool) :
    (state.turn i counterclockwise).x.natAbs ≤ state.x.natAbs + state.y.natAbs / 2 ^ i ∧
    (state.turn i counterclockwise).y.natAbs ≤ state.y.natAbs + state.x.natAbs / 2 ^ i := by
  have stepX := natAbs_tdiv_two_pow state.x i
  have stepY := natAbs_tdiv_two_pow state.y i
  unfold CordicState.turn
  cases counterclockwise <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;>
    first
    | (rw [← stepY]; exact Int.natAbs_sub_le _ _)
    | (rw [← stepY]; exact Int.natAbs_add_le _ _)
    | (rw [← stepX]; exact Int.natAbs_sub_le _ _)
    | (rw [← stepX]; exact Int.natAbs_add_le _ _)

theorem turn_angle_natAbs (state : CordicState) (i : Nat) (counterclockwise : Bool) :
    (state.turn i counterclockwise).angle.natAbs ≤ state.angle.natAbs + (CORDIC_ANGLES[i]!).natAbs := by
  unfold CordicState.turn
  cases counterclockwise <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact Int.natAbs_add_le _ _
  · exact Int.natAbs_sub_le _ _

/-- A bound on a component before turn `k`, from `bound` at the entry: each turn adds at most the
    bound shifted by the turn's index. -/
def cordicGrowth (bound : Nat) (k : Nat) : Nat :=
  (List.range k).foldl (fun current i => current + current / 2 ^ i) bound

/-- The magnitudes of the first `k` turn angles, added up. -/
def cordicAngleSum (k : Nat) : Nat :=
  (List.range k).foldl (fun sum i => sum + (CORDIC_ANGLES[i]!).natAbs) 0

theorem cordicStateBefore_succ (direction : CordicState → Bool) (k : Nat) (entry : CordicState) :
    cordicStateBefore direction (k + 1) entry =
      (cordicStateBefore direction k entry).turn k (direction (cordicStateBefore direction k entry)) := by
  simp [cordicStateBefore, List.range_succ, List.foldl_append]

theorem cordicGrowth_succ (bound k : Nat) :
    cordicGrowth bound (k + 1) = cordicGrowth bound k + cordicGrowth bound k / 2 ^ k := by
  simp [cordicGrowth, List.range_succ, List.foldl_append]

theorem cordicAngleSum_succ (k : Nat) :
    cordicAngleSum (k + 1) = cordicAngleSum k + (CORDIC_ANGLES[k]!).natAbs := by
  simp [cordicAngleSum, List.range_succ, List.foldl_append]

theorem div_add_div_le_add_div (a b c : Nat) : a / c + b / c ≤ (a + b) / c := by
  rcases Nat.eq_zero_or_pos c with zero | positive
  · simp [zero]
  · rw [Nat.le_div_iff_mul_le positive, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a c) (Nat.div_mul_le_self b c)

/-- Both components stay within the growth of their entry bound, whatever the turn directions. -/
theorem cordicStateBefore_components (direction : CordicState → Bool) (entry : CordicState) (bound : Nat)
    (entryX : entry.x.natAbs ≤ bound) (entryY : entry.y.natAbs ≤ bound) (k : Nat) :
    (cordicStateBefore direction k entry).x.natAbs ≤ cordicGrowth bound k ∧
      (cordicStateBefore direction k entry).y.natAbs ≤ cordicGrowth bound k := by
  induction k with
  | zero => exact ⟨entryX, entryY⟩
  | succ k previous =>
    rw [cordicStateBefore_succ, cordicGrowth_succ]
    obtain ⟨previousX, previousY⟩ := previous
    obtain ⟨turnX, turnY⟩ := turn_natAbs (cordicStateBefore direction k entry) k
      (direction (cordicStateBefore direction k entry))
    have shiftX := Nat.div_le_div_right (c := 2 ^ k) previousX
    have shiftY := Nat.div_le_div_right (c := 2 ^ k) previousY
    constructor <;> omega

/-- The sum of the two components' magnitudes stays within the growth of their sum at the entry. -/
theorem cordicStateBefore_sum (direction : CordicState → Bool) (entry : CordicState) (k : Nat) :
    (cordicStateBefore direction k entry).x.natAbs + (cordicStateBefore direction k entry).y.natAbs ≤
      cordicGrowth (entry.x.natAbs + entry.y.natAbs) k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k previous =>
    rw [cordicStateBefore_succ, cordicGrowth_succ]
    obtain ⟨turnX, turnY⟩ := turn_natAbs (cordicStateBefore direction k entry) k
      (direction (cordicStateBefore direction k entry))
    have together := div_add_div_le_add_div (cordicStateBefore direction k entry).x.natAbs
      (cordicStateBefore direction k entry).y.natAbs (2 ^ k)
    have shift := Nat.div_le_div_right (c := 2 ^ k) previous
    omega

theorem cordicStateBefore_angle (direction : CordicState → Bool) (entry : CordicState) (k : Nat) :
    (cordicStateBefore direction k entry).angle.natAbs ≤ entry.angle.natAbs + cordicAngleSum k := by
  induction k with
  | zero => simp [cordicStateBefore, cordicAngleSum]
  | succ k previous =>
    rw [cordicStateBefore_succ, cordicAngleSum_succ]
    have := turn_angle_natAbs (cordicStateBefore direction k entry) k (direction (cordicStateBefore direction k entry))
    omega

theorem entry_growth_within : ∀ k ≤ CORDIC_STEPS, cordicGrowth CORDIC_NUMBER_ENTRY_LIMIT k ≤ NUMBER_EXACT_LIMIT := by
  decide +kernel

theorem gain_growth_within : ∀ k ≤ CORDIC_STEPS, cordicGrowth CORDIC_GAIN_INVERSE.natAbs k ≤ NUMBER_EXACT_LIMIT := by
  decide +kernel

theorem angles_within : ∀ k ≤ CORDIC_STEPS, ROT_QUARTER_TURN.natAbs + cordicAngleSum k ≤ NUMBER_EXACT_LIMIT := by
  decide +kernel

/-- From an entry within the Number kernel's limit, and an entry angle of at most a quarter turn,
    every state of the vectoring loop is within 2^53. -/
theorem cordicVectoring_within (entry : CordicState)
    (entryX : entry.x.natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT) (entryY : entry.y.natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT)
    (entryAngle : entry.angle.natAbs ≤ ROT_QUARTER_TURN.natAbs) (k : Nat) (beforeEnd : k ≤ CORDIC_STEPS) :
    (cordicStateBefore (fun state => state.y < 0) k entry).within NUMBER_EXACT_LIMIT := by
  obtain ⟨x, y⟩ := cordicStateBefore_components (fun state => state.y < 0) entry _ entryX entryY k
  have angle := cordicStateBefore_angle (fun state => state.y < 0) entry k
  have growth := entry_growth_within k beforeEnd
  have angles := angles_within k beforeEnd
  exact ⟨by omega, by omega, by omega⟩

/-- `cordicCosSin` folds every angle into [0, ROT_QUARTER_TURN] before its loop. -/
theorem cordicCosSinFold_within (angle : Int) :
    0 ≤ (cordicCosSinFold angle).1 ∧ (cordicCosSinFold angle).1 ≤ ROT_QUARTER_TURN := by
  have nonnegative := Int.emod_nonneg angle (show ROT_TURN ≠ 0 by decide)
  have below := Int.emod_lt_of_pos angle (show 0 < ROT_TURN by decide)
  have turn : ROT_TURN = 2 ^ 42 := rfl
  have half : ROT_HALF_TURN = 2 ^ 41 := rfl
  have quarter : ROT_QUARTER_TURN = 2 ^ 40 := rfl
  unfold cordicCosSinFold
  dsimp only
  generalize angle % ROT_TURN = reduced at *
  generalize signedIs : (if reduced > ROT_HALF_TURN then reduced - ROT_TURN else reduced) = signed
  have signedRange : -ROT_HALF_TURN ≤ signed ∧ signed ≤ ROT_HALF_TURN := by
    rw [← signedIs]; split <;> omega
  generalize magnitudeIs : (if signed < 0 then -signed else signed) = magnitude
  have magnitudeRange : 0 ≤ magnitude ∧ magnitude ≤ ROT_HALF_TURN := by
    rw [← magnitudeIs]; split <;> omega
  split <;> simp only <;> omega

/-- From a folded angle, every state of the rotation loop is within 2^53. -/
theorem cordicRotation_within (residual : Int) (nonnegative : 0 ≤ residual)
    (withinQuarterTurn : residual ≤ ROT_QUARTER_TURN) (k : Nat) (beforeEnd : k ≤ CORDIC_STEPS) :
    (cordicStateBefore (fun state => state.angle ≥ 0) k ⟨CORDIC_GAIN_INVERSE, 0, residual⟩).within
      NUMBER_EXACT_LIMIT := by
  obtain ⟨x, y⟩ := cordicStateBefore_components (fun state => state.angle ≥ 0) ⟨CORDIC_GAIN_INVERSE, 0, residual⟩
    CORDIC_GAIN_INVERSE.natAbs (Nat.le_refl _) (by simp) k
  have angle := cordicStateBefore_angle (fun state => state.angle ≥ 0) ⟨CORDIC_GAIN_INVERSE, 0, residual⟩ k
  have growth := gain_growth_within k beforeEnd
  have angles := angles_within k beforeEnd
  have residualSize : residual.natAbs ≤ ROT_QUARTER_TURN.natAbs := by
    simp only [ROT_QUARTER_TURN, ROT_TURN] at *; omega
  exact ⟨by omega, by omega, by simp only at angle; omega⟩

/-! ## Square roots -/

theorem square_nonneg (value : Int) : 0 ≤ value * value := by
  rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _

/-- A Newton step from any positive root lands at or above the floor square root. -/
theorem newton_step_above (target root : Nat) (positive : 0 < root) :
    target < ((root + target / root) / 2 + 1) * ((root + target / root) / 2 + 1) := by
  generalize quotientIs : target / root = quotient
  have divided := Nat.div_add_mod target root
  have remainder := Nat.mod_lt target positive
  rw [quotientIs] at divided
  generalize remainderIs : target % root = rest at divided remainder
  generalize nextIs : (root + quotient) / 2 = next
  have halved : root + quotient ≤ 2 * next + 1 := by omega
  have doubled := Nat.mul_le_mul (Nat.succ_le_succ halved) (Nat.succ_le_succ halved)
  have amgm : 4 * (root * (quotient + 1)) ≤ (root + quotient + 1) * (root + quotient + 1) := by
    have square : (0 : Int) ≤ ((root : Int) - quotient - 1) * ((root : Int) - quotient - 1) := square_nonneg _
    have cast : ((4 * (root * (quotient + 1)) : Nat) : Int) ≤
        (((root + quotient + 1) * (root + quotient + 1) : Nat) : Int) := by
      push_cast; grind
    exact_mod_cast cast
  have below : target < root * (quotient + 1) := by grind
  grind

theorem isqrtDescend_above (target : Nat) (atLeastTwo : 2 ≤ target) :
    ∀ (steps root : Nat), target < (root + 1) * (root + 1) →
      target < (isqrtDescend target steps root + 1) * (isqrtDescend target steps root + 1) := by
  intro steps
  induction steps with
  | zero => intro root above; simpa [isqrtDescend] using above
  | succ steps previous =>
    intro root above
    have positive : 0 < root := by
      rcases Nat.eq_zero_or_pos root with zero | positive
      · subst zero; omega
      · exact positive
    unfold isqrtDescend
    simp only
    split
    · exact above
    · exact previous _ (newton_step_above target root positive)

theorem isqrtDescend_le (target : Nat) : ∀ (steps root : Nat), isqrtDescend target steps root ≤ root := by
  intro steps
  induction steps with
  | zero => intro root; simp [isqrtDescend]
  | succ steps previous =>
    intro root
    unfold isqrtDescend
    simp only
    split
    · exact Nat.le_refl _
    · rename_i notAbove; exact Nat.le_trans (previous _) (Nat.le_of_lt (Nat.lt_of_not_le notAbove))

theorem isqrt_start_above (target : Nat) :
    target < (2 ^ (Nat.log2 target / 2 + 1) + 1) * (2 ^ (Nat.log2 target / 2 + 1) + 1) := by
  have below := Nat.lt_log2_self (n := target)
  have power : 2 ^ (Nat.log2 target + 1) ≤ 2 ^ (Nat.log2 target / 2 + 1) * 2 ^ (Nat.log2 target / 2 + 1) := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have grows := Nat.mul_le_mul (Nat.le_succ (2 ^ (Nat.log2 target / 2 + 1))) (Nat.le_succ (2 ^ (Nat.log2 target / 2 + 1)))
  exact Nat.lt_of_lt_of_le below (Nat.le_trans power grows)

theorem isqrt_start_le (target : Nat) (nonzero : target ≠ 0) :
    2 ^ (Nat.log2 target / 2 + 1) * 2 ^ (Nat.log2 target / 2 + 1) ≤ 4 * target := by
  have above := Nat.log2_self_le nonzero
  rw [← Nat.pow_add]
  have exponents : Nat.log2 target / 2 + 1 + (Nat.log2 target / 2 + 1) ≤ Nat.log2 target + 2 := by omega
  calc 2 ^ (Nat.log2 target / 2 + 1 + (Nat.log2 target / 2 + 1)) ≤ 2 ^ (Nat.log2 target + 2) :=
        Nat.pow_le_pow_right (by decide) exponents
    _ = 4 * 2 ^ Nat.log2 target := by rw [Nat.pow_add]; omega
    _ ≤ 4 * target := by omega

theorem isqrt_nonneg (n : Int) : 0 ≤ isqrt n := by
  unfold isqrt; split
  · split <;> omega
  · exact Int.natCast_nonneg _

/-- `isqrt n` is at least the floor square root. -/
theorem isqrt_above (n : Int) (nonnegative : 0 ≤ n) : n < (isqrt n + 1) * (isqrt n + 1) := by
  unfold isqrt
  split
  · rename_i small
    have : n = 0 ∨ n = 1 := by omega
    rcases this with zero | one <;> subst_vars <;> decide
  · rename_i large
    have atLeastTwo : 2 ≤ n.toNat := by omega
    have above := isqrtDescend_above n.toNat atLeastTwo 256 _ (isqrt_start_above n.toNat)
    have cast : ((n.toNat : Nat) : Int) < (((isqrtDescend n.toNat 256 (2 ^ (Nat.log2 n.toNat / 2 + 1)) + 1) *
        (isqrtDescend n.toNat 256 (2 ^ (Nat.log2 n.toNat / 2 + 1)) + 1) : Nat) : Int) := Int.ofNat_lt.mpr above
    rw [Int.toNat_of_nonneg nonnegative] at cast
    push_cast at cast
    exact cast

/-- `isqrt n` is at most twice the square root. -/
theorem isqrt_le (n : Int) (nonnegative : 0 ≤ n) : isqrt n * isqrt n ≤ 4 * n := by
  unfold isqrt
  split
  · rename_i small
    have : n = 0 ∨ n = 1 := by omega
    rcases this with zero | one <;> subst_vars <;> decide
  · rename_i large
    have nonzero : n.toNat ≠ 0 := by omega
    have descent := isqrtDescend_le n.toNat 256 (2 ^ (Nat.log2 n.toNat / 2 + 1))
    have squared := Nat.mul_le_mul descent descent
    have start := isqrt_start_le n.toNat nonzero
    have cast : (((isqrtDescend n.toNat 256 (2 ^ (Nat.log2 n.toNat / 2 + 1))) *
        (isqrtDescend n.toNat 256 (2 ^ (Nat.log2 n.toNat / 2 + 1))) : Nat) : Int) ≤ ((4 * n.toNat : Nat) : Int) :=
      Int.ofNat_le.mpr (Nat.le_trans squared start)
    push_cast at cast
    rw [Int.toNat_of_nonneg nonnegative] at cast
    exact cast

/-! ## Quaternion norms

The norm of a product is the product of the norms, by the four-square identity, and truncating
each component of `FixedQuat.mul` toward zero only shrinks it. Every quaternion the predictor
builds comes from `cordicCosSin`, whose output the loop bound limits, through products, so each
has a norm a fixed bound limits. -/

def FixedQuat.normSquared (q : FixedQuat) : Int := q.x * q.x + q.y * q.y + q.z * q.z + q.w * q.w

theorem FixedQuat.normSquared_nonneg (q : FixedQuat) : 0 ≤ q.normSquared := by
  unfold FixedQuat.normSquared
  have := square_nonneg q.x; have := square_nonneg q.y; have := square_nonneg q.z; have := square_nonneg q.w
  omega

/-- Truncating division never moves a value away from zero: `(p / d) * d` is at most `p` in size. -/
theorem tdiv_mul_self_le (p d : Int) : Int.tdiv p d * Int.tdiv p d * (d * d) ≤ p * p := by
  have key : (Int.tdiv p d).natAbs * d.natAbs ≤ p.natAbs := by
    rw [Int.natAbs_tdiv]; exact Nat.div_mul_le_self _ _
  have squared := Nat.mul_le_mul key key
  have quotientSquare := Int.natAbs_mul_self' (Int.tdiv p d)
  have divisorSquare := Int.natAbs_mul_self' d
  have dividendSquare := Int.natAbs_mul_self' p
  have cast : (((Int.tdiv p d).natAbs * d.natAbs * ((Int.tdiv p d).natAbs * d.natAbs) : Nat) : Int) ≤
      ((p.natAbs * p.natAbs : Nat) : Int) := Int.ofNat_le.mpr squared
  push_cast at cast
  grind

theorem mul_normSquared (a b : FixedQuat) :
    (a.mul b).normSquared * (ROT_ONE * ROT_ONE) ≤ a.normSquared * b.normSquared := by
  have x := tdiv_mul_self_le (a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y) ROT_ONE
  have y := tdiv_mul_self_le (a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x) ROT_ONE
  have z := tdiv_mul_self_le (a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w) ROT_ONE
  have w := tdiv_mul_self_le (a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z) ROT_ONE
  have fourSquares : (a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y) * (a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y)
      + (a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x) * (a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x)
      + (a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w) * (a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w)
      + (a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z) * (a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z)
      = a.normSquared * b.normSquared := by
    unfold FixedQuat.normSquared; grind
  unfold FixedQuat.mul FixedQuat.normSquared at *
  simp only at *
  grind

theorem mul_normSquared_le (a b : FixedQuat) (boundA boundB : Int) (withinA : a.normSquared ≤ boundA)
    (withinB : b.normSquared ≤ boundB) : (a.mul b).normSquared ≤ boundA * boundB / (ROT_ONE * ROT_ONE) := by
  rw [Int.le_ediv_iff_mul_le (by decide)]
  have product := Int.mul_le_mul withinA withinB (FixedQuat.normSquared_nonneg b)
    (Int.le_trans (FixedQuat.normSquared_nonneg a) withinA)
  exact Int.le_trans (mul_normSquared a b) product

theorem conj_normSquared (q : FixedQuat) : q.conj.normSquared = q.normSquared := by
  unfold FixedQuat.conj FixedQuat.normSquared; simp only; grind

theorem alignTo_normSquared (reference q : FixedQuat) : (reference.alignTo q).normSquared = q.normSquared := by
  unfold FixedQuat.alignTo
  split
  · unfold FixedQuat.neg FixedQuat.normSquared; simp only; grind
  · rfl

/-! ## The quaternions of the predictor

The bounds below are generic in the bound on `cos² + sin²` and in the gain, and only the last
step puts in the CORDIC constants. So no proof leaves the kernel a closed CORDIC constant to
unfold: it would compute `CORDIC_GAIN_INVERSE` again for every comparison. -/

/-- `|x| + |y|` after the rotation loop from `(gain, 0)` is at most the growth of `gain`, so
    `x² + y²` is at most its square. -/
theorem cordicRotation_squares (gain residual : Int) :
    (cordicRotation ⟨gain, 0, residual⟩).x * (cordicRotation ⟨gain, 0, residual⟩).x +
        (cordicRotation ⟨gain, 0, residual⟩).y * (cordicRotation ⟨gain, 0, residual⟩).y ≤
      (cordicGrowth gain.natAbs CORDIC_STEPS : Int) * cordicGrowth gain.natAbs CORDIC_STEPS := by
  have sum := cordicStateBefore_sum (fun state => state.angle ≥ 0) ⟨gain, 0, residual⟩ CORDIC_STEPS
  rw [← cordicRotation_eq] at sum
  simp only [Int.natAbs_zero, Nat.add_zero] at sum
  generalize cordicRotation ⟨gain, 0, residual⟩ = turned at *
  generalize cordicGrowth gain.natAbs CORDIC_STEPS = growth at *
  have expand : turned.x.natAbs * turned.x.natAbs + turned.y.natAbs * turned.y.natAbs ≤
      (turned.x.natAbs + turned.y.natAbs) * (turned.x.natAbs + turned.y.natAbs) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have natSquares := Nat.le_trans expand (Nat.mul_self_le_mul_self sum)
  have cast : ((turned.x.natAbs * turned.x.natAbs + turned.y.natAbs * turned.y.natAbs : Nat) : Int) ≤
      ((growth * growth : Nat) : Int) := Int.ofNat_le.mpr natSquares
  push_cast at cast
  rw [Int.natAbs_mul_self', Int.natAbs_mul_self'] at cast
  exact cast

/-- `|cos| + |sin|` from `cordicCosSin` is at most this: the growth of `(1/K, 0)` over the turns. -/
def COS_SIN_SUM_BOUND : Nat := cordicGrowth CORDIC_GAIN_INVERSE.natAbs CORDIC_STEPS

def COS_SIN_SQUARED_BOUND : Int := COS_SIN_SUM_BOUND * COS_SIN_SUM_BOUND

theorem cordicCosSin_squares (angle : Int) :
    (cordicCosSin angle).1 * (cordicCosSin angle).1 + (cordicCosSin angle).2 * (cordicCosSin angle).2 ≤
      COS_SIN_SQUARED_BOUND := by
  unfold COS_SIN_SQUARED_BOUND COS_SIN_SUM_BOUND cordicCosSin
  generalize cordicCosSinFold angle = folded
  obtain ⟨residual, cosineFlips, sineFlips⟩ := folded
  dsimp only
  have squares := cordicRotation_squares CORDIC_GAIN_INVERSE residual
  generalize cordicRotation ⟨CORDIC_GAIN_INVERSE, 0, residual⟩ = turned at *
  cases cosineFlips <;> cases sineFlips <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_mul_neg] <;>
    exact squares

theorem swing_normSquared (swingX swingZ swingCos swingSin length bound : Int)
    (cosSin : swingCos * swingCos + swingSin * swingSin ≤ bound)
    (lengthAbove : (swingX * swingX + swingZ * swingZ) * ROT_ONE * ROT_ONE < (length + 1) * (length + 1))
    (lengthLarge : ROT_ONE ≤ length) :
    (Int.tdiv (swingSin * swingX * ROT_ONE) length * Int.tdiv (swingSin * swingX * ROT_ONE) length
      + Int.tdiv (swingSin * swingZ * ROT_ONE) length * Int.tdiv (swingSin * swingZ * ROT_ONE) length
      + swingCos * swingCos) * ROT_ONE ≤ bound * (ROT_ONE + 3) := by
  have onePositive : 0 < ROT_ONE := by decide
  have alongX := tdiv_mul_self_le (swingSin * swingX * ROT_ONE) length
  have alongZ := tdiv_mul_self_le (swingSin * swingZ * ROT_ONE) length
  generalize Int.tdiv (swingSin * swingX * ROT_ONE) length = x at *
  generalize Int.tdiv (swingSin * swingZ * ROT_ONE) length = z at *
  have sineSquare := square_nonneg swingSin
  have cosineSquare := square_nonneg swingCos
  have lengthPositive : 0 < length := by omega
  have lengthSquarePositive : 0 < length * length := Int.mul_pos lengthPositive lengthPositive
  -- (x² + z²)·L² ≤ s²·(sx² + sz²)·ONE² ≤ s²·(L + 1)²
  have byLength : (x * x + z * z) * (length * length) ≤
      swingSin * swingSin * ((length + 1) * (length + 1)) := by
    have weak : (swingX * swingX + swingZ * swingZ) * ROT_ONE * ROT_ONE ≤ (length + 1) * (length + 1) :=
      Int.le_of_lt lengthAbove
    have scaled := Int.mul_le_mul_of_nonneg_left weak sineSquare
    grind
  -- (L + 1)²·ONE ≤ L²·(ONE + 3), because ONE ≤ L
  have stretch : (length + 1) * (length + 1) * ROT_ONE ≤ length * length * (ROT_ONE + 3) := by
    have first := Int.mul_le_mul_of_nonneg_left lengthLarge (show 0 ≤ 2 * length + 1 by omega)
    have second := Int.mul_le_mul_of_nonneg_right (show 2 * length + 1 ≤ 3 * length by omega)
      (Int.le_of_lt lengthPositive)
    grind
  have widened := Int.mul_le_mul_of_nonneg_left stretch sineSquare
  have scaledByOne := Int.mul_le_mul_of_nonneg_right byLength (Int.le_of_lt onePositive)
  have cancelled : (x * x + z * z) * ROT_ONE ≤ swingSin * swingSin * (ROT_ONE + 3) := by
    apply Int.le_of_mul_le_mul_right _ lengthSquarePositive
    grind
  have cosineWidened := Int.mul_le_mul_of_nonneg_left (show ROT_ONE ≤ ROT_ONE + 3 by omega) cosineSquare
  have bounded := Int.mul_le_mul_of_nonneg_right cosSin (show 0 ≤ ROT_ONE + 3 by omega)
  grind

theorem one_squared_within : ROT_ONE * ROT_ONE ≤ COS_SIN_SQUARED_BOUND := by decide +kernel

/-- The squared norm of the swing quaternion of `quatOfCodes`, from a bound on `cos² + sin²`. -/
def swingNormBound (cosSinBound : Int) : Int := cosSinBound * (ROT_ONE + 3) / ROT_ONE

/-- The squared norm of any `quatOfCodes`, from a bound on `cos² + sin²`. -/
def codesNormBound (cosSinBound : Int) : Int := swingNormBound cosSinBound * cosSinBound / (ROT_ONE * ROT_ONE)

/-- The squared norm of any `expHalf`, from a bound on `cos² + sin²`. -/
def expNormBound (cosSinBound : Int) : Int := 3 * cosSinBound

/-- A swing at least one code long is at least `ROT_ONE` long in Q40. -/
theorem isqrt_one_squared_le (n : Int) (atLeastOne : 1 ≤ n) : ROT_ONE ≤ isqrt (n * ROT_ONE * ROT_ONE) := by
  have onePositive : 0 < ROT_ONE := by decide
  have nonnegative : 0 ≤ n * ROT_ONE * ROT_ONE := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have above := isqrt_above _ nonnegative
  have rootNonnegative := isqrt_nonneg (n * ROT_ONE * ROT_ONE)
  have scaled : ROT_ONE * ROT_ONE ≤ n * ROT_ONE * ROT_ONE := by
    have := Int.mul_le_mul_of_nonneg_right atLeastOne (Int.le_of_lt (Int.mul_pos onePositive onePositive))
    rw [Int.one_mul, ← Int.mul_assoc] at this
    exact this
  generalize isqrt (n * ROT_ONE * ROT_ONE) = root at *
  apply Int.not_lt.mp
  intro small
  have squared := Int.mul_self_le_mul_self (show 0 ≤ root + 1 by omega) (show root + 1 ≤ ROT_ONE by omega)
  omega

section Norms

variable (cosSinBound : Int)
  (cosSinWithin : ∀ angle, (cordicCosSin angle).1 * (cordicCosSin angle).1 +
    (cordicCosSin angle).2 * (cordicCosSin angle).2 ≤ cosSinBound)
  (oneWithin : ROT_ONE * ROT_ONE ≤ cosSinBound)
include cosSinWithin oneWithin

theorem quatOfCodes_normSquared_le (swingX swingZ twist : Int) :
    (quatOfCodes swingX swingZ twist).normSquared ≤ codesNormBound cosSinBound := by
  have onePositive : (0 : Int) < ROT_ONE := by decide
  have twistBound := cosSinWithin (twist * TWIST_HALF_ANGLE_PER_CODE)
  unfold quatOfCodes
  dsimp only
  generalize cordicCosSin (twist * TWIST_HALF_ANGLE_PER_CODE) = twistPair at twistBound ⊢
  obtain ⟨twistCos, twistSin⟩ := twistPair
  dsimp only at twistBound ⊢
  have twistNorm : (⟨0, twistSin, 0, twistCos⟩ : FixedQuat).normSquared ≤ cosSinBound := by
    unfold FixedQuat.normSquared; dsimp only; omega
  unfold codesNormBound
  apply mul_normSquared_le _ _ (swingNormBound cosSinBound) cosSinBound _ twistNorm
  split
  next noSwing =>
    unfold FixedQuat.normSquared swingNormBound
    dsimp only
    rw [Int.le_ediv_iff_mul_le onePositive]
    have widened := Int.mul_le_mul oneWithin (show ROT_ONE ≤ ROT_ONE + 3 by omega) (Int.le_of_lt onePositive)
      (Int.le_trans (Int.le_of_lt (Int.mul_pos onePositive onePositive)) oneWithin)
    simp only [Int.mul_zero, Int.zero_add]
    exact widened
  next someSwing =>
    dsimp only
    have lengthSquaredPositive : 1 ≤ swingX * swingX + swingZ * swingZ := by
      have := square_nonneg swingX; have := square_nonneg swingZ
      simp only [beq_iff_eq] at someSwing
      omega
    have nonnegative : 0 ≤ (swingX * swingX + swingZ * swingZ) * ROT_ONE * ROT_ONE :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt onePositive)) (Int.le_of_lt onePositive)
    have lengthAbove := isqrt_above _ nonnegative
    have lengthLarge := isqrt_one_squared_le _ lengthSquaredPositive
    generalize isqrt ((swingX * swingX + swingZ * swingZ) * ROT_ONE * ROT_ONE) = length at *
    have swingBound := cosSinWithin (rdiv (length * ROT_QUARTER_TURN) (SWING_CODE_MAX * ROT_ONE))
    generalize cordicCosSin (rdiv (length * ROT_QUARTER_TURN) (SWING_CODE_MAX * ROT_ONE)) = swingPair at *
    obtain ⟨swingCos, swingSin⟩ := swingPair
    dsimp only at swingBound ⊢
    have swing := swing_normSquared swingX swingZ swingCos swingSin length _ swingBound lengthAbove lengthLarge
    unfold FixedQuat.normSquared swingNormBound
    dsimp only
    rw [Int.le_ediv_iff_mul_le onePositive]
    simp only [Int.mul_zero, Int.add_zero]
    exact swing

theorem expHalf_normSquared_le (l : LogVector) : (expHalf l).normSquared ≤ expNormBound cosSinBound := by
  have oneSquaredNonnegative : (0 : Int) ≤ ROT_ONE * ROT_ONE := by decide
  unfold expHalf
  dsimp only
  generalize clampLog l.x = vectorX
  generalize clampLog l.y = vectorY
  generalize clampLog l.z = vectorZ
  have lengthIs : LogVector.length ⟨vectorX, vectorY, vectorZ⟩ =
      isqrt (vectorX * vectorX + vectorY * vectorY + vectorZ * vectorZ) := rfl
  have nonnegative : 0 ≤ vectorX * vectorX + vectorY * vectorY + vectorZ * vectorZ := by
    have := square_nonneg vectorX; have := square_nonneg vectorY; have := square_nonneg vectorZ; omega
  have above := isqrt_above _ nonnegative
  have lengthNonnegative := isqrt_nonneg (vectorX * vectorX + vectorY * vectorY + vectorZ * vectorZ)
  rw [lengthIs]
  generalize isqrt (vectorX * vectorX + vectorY * vectorY + vectorZ * vectorZ) = length at *
  split
  next =>
    unfold FixedQuat.normSquared FixedQuat.identity expNormBound
    dsimp only
    omega
  next nonzero =>
    have lengthPositive : 0 < length := by simp only [beq_iff_eq] at nonzero; omega
    have cosSin := cosSinWithin length
    generalize cordicCosSin length = pair at *
    obtain ⟨cosine, sine⟩ := pair
    dsimp only at cosSin ⊢
    have alongX := tdiv_mul_self_le (vectorX * sine) length
    have alongY := tdiv_mul_self_le (vectorY * sine) length
    have alongZ := tdiv_mul_self_le (vectorZ * sine) length
    unfold FixedQuat.normSquared expNormBound
    dsimp only
    generalize Int.tdiv (vectorX * sine) length = x at *
    generalize Int.tdiv (vectorY * sine) length = y at *
    generalize Int.tdiv (vectorZ * sine) length = z at *
    have sineSquare := square_nonneg sine
    have cosineSquare := square_nonneg cosine
    have lengthSquarePositive : 0 < length * length := Int.mul_pos lengthPositive lengthPositive
    -- |v|² < (L + 1)², and 2L + 1 ≤ 2L² + L², so |v|² ≤ 3L²
    have vectorWithin : vectorX * vectorX + vectorY * vectorY + vectorZ * vectorZ ≤ 3 * (length * length) := by
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ length by omega) (Int.le_of_lt lengthPositive)
      grind
    have scaled := Int.mul_le_mul_of_nonneg_left vectorWithin sineSquare
    have cancelled : x * x + y * y + z * z ≤ 3 * (sine * sine) := by
      apply Int.le_of_mul_le_mul_right _ lengthSquarePositive
      grind
    omega

end Norms

/-- The squared norm of any `quatOfCodes`. -/
def CODES_BOUND : Int := codesNormBound COS_SIN_SQUARED_BOUND

/-- The squared norm of any `expHalf`. -/
def EXP_BOUND : Int := expNormBound COS_SIN_SQUARED_BOUND

theorem quatOfCodes_normSquared (swingX swingZ twist : Int) :
    (quatOfCodes swingX swingZ twist).normSquared ≤ CODES_BOUND :=
  quatOfCodes_normSquared_le _ cordicCosSin_squares one_squared_within swingX swingZ twist

theorem expHalf_normSquared (l : LogVector) : (expHalf l).normSquared ≤ EXP_BOUND :=
  expHalf_normSquared_le _ cordicCosSin_squares one_squared_within l

theorem quatOfCodeTriple_normSquared (codes : Codes) : (quatOfCodeTriple codes).normSquared ≤ CODES_BOUND :=
  quatOfCodes_normSquared _ _ _

/-! ## The guard -/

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

/-- An entry the guard lets through starts a vectoring loop that stays within 2^53: the entry's
    angle is 0 or a quarter turn. -/
theorem cordicAtan2_vectoring_within (y x : Int)
    (entryX : (cordicAtan2Entry y x).x.natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT)
    (entryY : (cordicAtan2Entry y x).y.natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT) (k : Nat) (beforeEnd : k ≤ CORDIC_STEPS) :
    (cordicStateBefore (fun state => state.y < 0) k (cordicAtan2Entry y x)).within NUMBER_EXACT_LIMIT := by
  apply cordicVectoring_within _ entryX entryY _ k beforeEnd
  unfold cordicAtan2Entry
  dsimp only
  split <;> simp

/-- The entry scales a coordinate up to `CORDIC_INPUT_BITS` bits at most, or leaves it alone. -/
theorem scaled_within (value : Nat) (largest : Int) (atMost : value ≤ largest.natAbs)
    (within : largest.natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT) :
    value * 2 ^ (CORDIC_INPUT_BITS - bitLength largest) ≤ CORDIC_NUMBER_ENTRY_LIMIT := by
  unfold bitLength CORDIC_INPUT_BITS CORDIC_NUMBER_ENTRY_LIMIT at *
  split
  next zero =>
    have : largest = 0 := by simpa using zero
    subst this
    have : value = 0 := by simp at atMost; omega
    subst this
    simp
  next nonzero =>
    have below := Nat.lt_log2_self (n := largest.natAbs)
    by_cases fits : Nat.log2 largest.natAbs + 1 ≤ 41
    · have widened := Nat.mul_le_mul_right (2 ^ (41 - (Nat.log2 largest.natAbs + 1))) atMost
      have shifted := Nat.mul_lt_mul_of_pos_right below (Nat.two_pow_pos (41 - (Nat.log2 largest.natAbs + 1)))
      rw [← Nat.pow_add, Nat.add_sub_of_le fits] at shifted
      have : (2 : Nat) ^ 41 ≤ 2 ^ 50 := Nat.pow_le_pow_right (by decide) (by decide)
      omega
    · have : 41 - (Nat.log2 largest.natAbs + 1) = 0 := by omega
      rw [this, Nat.pow_zero, Nat.mul_one]
      omega

theorem cordicAtan2WithinGuard_of_within (y x : Int) (withinY : y.natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT)
    (withinX : x.natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT) : cordicAtan2WithinGuard y x := by
  right
  unfold cordicAtan2Entry
  dsimp only
  have largestWithin : (max (x.natAbs : Int) (y.natAbs : Int)).natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT := by omega
  have scaledX := scaled_within x.natAbs (max (x.natAbs : Int) (y.natAbs : Int)) (by omega) largestWithin
  have scaledY := scaled_within y.natAbs (max (x.natAbs : Int) (y.natAbs : Int)) (by omega) largestWithin
  generalize CORDIC_INPUT_BITS - bitLength (max (x.natAbs : Int) (y.natAbs : Int)) = shift at *
  have natAbsScaled : ∀ value : Int, (value * 2 ^ shift).natAbs = value.natAbs * 2 ^ shift := by
    intro value; rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
  have natAbsMagnitude : (if y < 0 then -y else y).natAbs = y.natAbs := by split <;> simp
  split <;> simp only [Int.natAbs_neg, natAbsScaled, natAbsMagnitude] <;> exact ⟨by omega, by omega⟩

/-- An arctangent that is `cordicAtan2` wherever both coordinates are within the limit. -/
def AgreesWithinLimit (atan2 : Int → Int → Int) : Prop :=
  ∀ y x : Int, y.natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT → x.natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT →
    atan2 y x = cordicAtan2 y x

theorem guardedAtan2_agrees (fallback : Int → Int → Int) : AgreesWithinLimit (guardedAtan2 fallback) := by
  intro y x withinY withinX
  unfold guardedAtan2
  split
  · rfl
  · exact absurd (cordicAtan2WithinGuard_of_within y x withinY withinX) ‹_›

/-! ## Every arctangent of the predictor is within the limit -/

/-- The predictor passes `atan2` only quaternions whose squared norm is within this. -/
def QUATERNION_NORM_LIMIT : Int := 2 ^ 98

theorem natAbs_le_of_mul_self_le (value : Int) (bound : Nat) (within : value * value ≤ (bound : Int) * bound) :
    value.natAbs ≤ bound := by
  apply Nat.le_of_not_lt
  intro over
  have squared := Nat.mul_self_lt_mul_self over
  have cast : ((bound * bound : Nat) : Int) < ((value.natAbs * value.natAbs : Nat) : Int) := Int.ofNat_lt.mpr squared
  push_cast at cast
  rw [Int.natAbs_mul_self'] at cast
  omega

/-- A value whose square is within four times `QUATERNION_NORM_LIMIT` is within the entry limit. -/
theorem within_limit_of_square (value : Int) (within : value * value ≤ 4 * QUATERNION_NORM_LIMIT) :
    value.natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT :=
  natAbs_le_of_mul_self_le value _ (Int.le_trans within (by decide))

theorem isqrt_within_limit (n : Int) (nonnegative : 0 ≤ n) (within : n ≤ QUATERNION_NORM_LIMIT) :
    (isqrt n).natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT :=
  within_limit_of_square _ (Int.le_trans (isqrt_le n nonnegative) (by omega))

theorem component_within_limit (value : Int) (within : value * value ≤ QUATERNION_NORM_LIMIT) :
    value.natAbs ≤ CORDIC_NUMBER_ENTRY_LIMIT :=
  within_limit_of_square _ (by have : (0 : Int) ≤ QUATERNION_NORM_LIMIT := by decide
                               omega)

theorem blend_normSquared (codesFrom : Codes) (l : LogVector) :
    ((quatOfCodeTriple codesFrom).mul (expHalf l)).conj.normSquared ≤
      CODES_BOUND * EXP_BOUND / (ROT_ONE * ROT_ONE) := by
  rw [conj_normSquared]
  exact mul_normSquared_le _ _ _ _ (quatOfCodeTriple_normSquared _) (expHalf_normSquared _)

theorem inverse_within (codesFrom : Codes) (l : LogVector) (q : FixedQuat) (within : q.normSquared ≤ CODES_BOUND) :
    (((quatOfCodeTriple codesFrom).mul (expHalf l)).conj.mul q).normSquared ≤ QUATERNION_NORM_LIMIT :=
  Int.le_trans (mul_normSquared_le _ _ _ _ (blend_normSquared codesFrom l) within) (by decide +kernel)

section Agreement

variable {atan2 : Int → Int → Int} (agrees : AgreesWithinLimit atan2)
include agrees

theorem logHalfWith_agrees (q : FixedQuat) (within : q.normSquared ≤ QUATERNION_NORM_LIMIT) :
    logHalfWith atan2 q = logHalfWith cordicAtan2 q := by
  have := square_nonneg q.x; have := square_nonneg q.y; have := square_nonneg q.z; have := square_nonneg q.w
  unfold FixedQuat.normSquared at within
  have length := isqrt_within_limit (q.x * q.x + q.y * q.y + q.z * q.z) (by omega) (by omega)
  have w := component_within_limit q.w (by omega)
  unfold logHalfWith FixedQuat.vectorLength
  dsimp only
  rw [agrees _ _ length w]

theorem nearestLogHalfWith_agrees (q : FixedQuat) (neighbor : LogVector)
    (within : q.normSquared ≤ QUATERNION_NORM_LIMIT) :
    nearestLogHalfWith atan2 q neighbor = nearestLogHalfWith cordicAtan2 q neighbor := by
  have := square_nonneg q.x; have := square_nonneg q.y; have := square_nonneg q.z; have := square_nonneg q.w
  unfold FixedQuat.normSquared at within
  have length := isqrt_within_limit (q.x * q.x + q.y * q.y + q.z * q.z) (by omega) (by omega)
  have w := component_within_limit q.w (by omega)
  unfold nearestLogHalfWith FixedQuat.vectorLength
  dsimp only
  rw [agrees _ _ length w]

theorem codesOfQuatWith_agrees (round : Int → Int → Int) (q : FixedQuat)
    (within : q.normSquared ≤ QUATERNION_NORM_LIMIT) :
    codesOfQuatWith round atan2 q = codesOfQuatWith round cordicAtan2 q := by
  have := square_nonneg q.x; have := square_nonneg q.y; have := square_nonneg q.z; have := square_nonneg q.w
  unfold FixedQuat.normSquared at within
  have swingXZ := isqrt_within_limit (q.x * q.x + q.z * q.z) (by omega) (by omega)
  have swingW := isqrt_within_limit (q.y * q.y + q.w * q.w) (by omega) (by omega)
  have y := component_within_limit q.y (by omega)
  have w := component_within_limit q.w (by omega)
  unfold codesOfQuatWith
  dsimp only
  rw [agrees _ _ y w, agrees _ _ swingXZ swingW]

/-! The quaternions the predictor passes, by their shapes in `predictRotCodesWith`. -/

theorem step_agrees (codesFrom codesTo : Codes) :
    logHalfWith atan2 ((quatOfCodeTriple codesFrom).conj.mul
        ((quatOfCodeTriple codesFrom).alignTo (quatOfCodeTriple codesTo))) =
      logHalfWith cordicAtan2 ((quatOfCodeTriple codesFrom).conj.mul
        ((quatOfCodeTriple codesFrom).alignTo (quatOfCodeTriple codesTo))) := by
  apply logHalfWith_agrees agrees
  refine Int.le_trans (mul_normSquared_le _ _ CODES_BOUND CODES_BOUND ?_ ?_) (by decide +kernel)
  · rw [conj_normSquared]; exact quatOfCodeTriple_normSquared _
  · rw [alignTo_normSquared]; exact quatOfCodeTriple_normSquared _

theorem logFrom_agrees (codesFrom : Codes) (l : LogVector) :
    logHalfWith atan2 (((quatOfCodeTriple codesFrom).mul (expHalf l)).conj.mul (quatOfCodeTriple codesFrom)) =
      logHalfWith cordicAtan2
        (((quatOfCodeTriple codesFrom).mul (expHalf l)).conj.mul (quatOfCodeTriple codesFrom)) :=
  logHalfWith_agrees agrees _ (inverse_within _ _ _ (quatOfCodeTriple_normSquared _))

theorem logAligned_agrees (codesFrom codesOther : Codes) (l : LogVector) :
    logHalfWith atan2 (((quatOfCodeTriple codesFrom).mul (expHalf l)).conj.mul
        ((quatOfCodeTriple codesFrom).alignTo (quatOfCodeTriple codesOther))) =
      logHalfWith cordicAtan2 (((quatOfCodeTriple codesFrom).mul (expHalf l)).conj.mul
        ((quatOfCodeTriple codesFrom).alignTo (quatOfCodeTriple codesOther))) :=
  logHalfWith_agrees agrees _ (inverse_within _ _ _ (by rw [alignTo_normSquared]; exact quatOfCodeTriple_normSquared _))

theorem logPrePre_agrees (codesFrom codesPre codesPrePre : Codes) (l neighbor : LogVector) :
    nearestLogHalfWith atan2 (((quatOfCodeTriple codesFrom).mul (expHalf l)).conj.mul
        (((quatOfCodeTriple codesFrom).alignTo (quatOfCodeTriple codesPre)).alignTo (quatOfCodeTriple codesPrePre)))
        neighbor =
      nearestLogHalfWith cordicAtan2 (((quatOfCodeTriple codesFrom).mul (expHalf l)).conj.mul
        (((quatOfCodeTriple codesFrom).alignTo (quatOfCodeTriple codesPre)).alignTo (quatOfCodeTriple codesPrePre)))
        neighbor :=
  nearestLogHalfWith_agrees agrees _ _
    (inverse_within _ _ _ (by rw [alignTo_normSquared]; exact quatOfCodeTriple_normSquared _))

theorem output_agrees (round : Int → Int → Int) (codesFrom : Codes) (l value : LogVector) :
    codesOfQuatWith round atan2 (((quatOfCodeTriple codesFrom).mul (expHalf l)).mul (expHalf value)) =
      codesOfQuatWith round cordicAtan2 (((quatOfCodeTriple codesFrom).mul (expHalf l)).mul (expHalf value)) := by
  apply codesOfQuatWith_agrees agrees
  refine Int.le_trans (mul_normSquared_le _ _ (CODES_BOUND * EXP_BOUND / (ROT_ONE * ROT_ONE)) _ ?_
    (expHalf_normSquared value)) (by decide +kernel)
  have := blend_normSquared codesFrom l
  rwa [conj_normSquared] at this

/-- Any arctangent that is `cordicAtan2` within the limit predicts the same codes. -/
theorem predictRotCodesWith_agrees (round : Int → Int → Int) (s3 s2 s1 s0 : Codes) (d3 d2 d1 lag : Int) :
    predictRotCodesWith round atan2 s3 s2 s1 s0 d3 d2 d1 lag =
      predictRotCodesWith round cordicAtan2 s3 s2 s1 s0 d3 d2 d1 lag := by
  simp only [predictRotCodesWith, step_agrees agrees, logFrom_agrees agrees, logAligned_agrees agrees,
    logPrePre_agrees agrees, output_agrees agrees]

end Agreement

/-- No `cordicAtan2` call of the predictor goes past the guard, whatever the codes, spacings, lag
    and output rounding. So whatever happens past the guard, a refusal or any other arctangent, no
    prediction changes. The site lemmas above bound the arguments of every call, also the one
    `nearestLogHalfWith` makes before it knows whether it needs the angle, which JavaScript
    evaluates. -/
theorem predictRot_atan2_within_guard (fallback : Int → Int → Int) (round : Int → Int → Int)
    (s3 s2 s1 s0 : Codes) (d3 d2 d1 lag : Int) :
    predictRotCodesWith round (guardedAtan2 fallback) s3 s2 s1 s0 d3 d2 d1 lag =
      predictRotCodesWith round cordicAtan2 s3 s2 s1 s0 d3 d2 d1 lag :=
  predictRotCodesWith_agrees (guardedAtan2_agrees fallback) round s3 s2 s1 s0 d3 d2 d1 lag

end EntityPacket
