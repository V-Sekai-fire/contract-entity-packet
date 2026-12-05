import EntityPacket.PredictRot
open EntityPacket

/-- `lake exe predict_rot_check` must pass. `lake exe predict_rot_check plant` swaps in the
    floor-division kernel and must fail on the odd-symmetry check. -/
def main (args : List String) : IO UInt32 := do
  let plant := args.contains "plant"
  let predict := if plant then predictRotCodeFloor else predictRotCode
  let vs := predictRotVectors 20000
  let mut fails : Array String := #[]
  -- lag 0 is the newest code
  let mut lag0Bad := 0
  for (axis, r0, r1, r2, r3, _) in vs do
    if predict axis r0 r1 r2 r3 0 != r3 then lag0Bad := lag0Bad + 1
  if lag0Bad > 0 then fails := fails.push s!"lag 0: {lag0Bad} mismatches"
  -- a constant turn continues exactly: Makima passes through constants
  let mut constBad := 0
  for axis in [0:3] do
    for turn in ([-4000, -77, -1, 0, 1, 77, 4000] : List Int) do
      for lag in [1:65] do
        let l : Int := Int.ofNat lag
        let r3 : Int := if axis == TWIST_AXIS then 31000 else 1000
        let want := codeAdvance axis r3 (turn * l)
        if predict axis (r3 - 3 * turn) (r3 - 2 * turn) (r3 - turn) r3 l != want then constBad := constBad + 1
  if constBad > 0 then fails := fails.push s!"constant turn: {constBad} mismatches"
  -- the twist is a circle: turning every code by the same amount turns the prediction by it
  let mut circleBad := 0
  for (axis, r0, r1, r2, r3, l) in vs do
    if axis == TWIST_AXIS then
      let k : Int := 12345
      let shifted := predict axis (wrapCode (r0 + k)) (wrapCode (r1 + k)) (wrapCode (r2 + k)) (wrapCode (r3 + k)) (Int.ofNat l)
      if shifted != wrapCode (predict axis r0 r1 r2 r3 (Int.ofNat l) + k) then circleBad := circleBad + 1
  if circleBad > 0 then fails := fails.push s!"twist offset: {circleBad} mismatches"
  -- odd symmetry on a swing axis away from the saturation edge (catches floor-rounding bias)
  let mut oddBad := 0
  let mut oddChecked := 0
  for (axis, r0, r1, r2, r3, l) in vs do
    let inside := fun (c : Int) => c > -32768
    if axis != TWIST_AXIS && inside r0 && inside r1 && inside r2 && inside r3 then
      let p := predict axis r0 r1 r2 r3 (Int.ofNat l)
      if p > -32767 && p < 32767 then
        oddChecked := oddChecked + 1
        if predict axis (-r0) (-r1) (-r2) (-r3) (Int.ofNat l) != -p then oddBad := oddBad + 1
  if oddBad > 0 then fails := fails.push s!"odd symmetry: {oddBad} of {oddChecked} swing vectors"
  -- the result is always a code
  let mut rangeBad := 0
  for (axis, r0, r1, r2, r3, l) in vs do
    let p := predict axis r0 r1 r2 r3 (Int.ofNat l)
    if p < -32768 || p > 32767 then rangeBad := rangeBad + 1
  if rangeBad > 0 then fails := fails.push s!"range: {rangeBad} results are not Int16"
  IO.println s!"checked {vs.size} vectors ({oddChecked} for odd symmetry)"
  if fails.isEmpty then
    IO.println "predict_rot_check: PASS"
    return 0
  for f in fails do IO.println s!"predict_rot_check FAIL {f}"
  return 1
