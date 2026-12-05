/-
The CORDIC bounds of PredictRotBound.lean are proved, not assumed.

  lake env lean test/predict_rot_proved.lean

A theorem that rests on `sorry`, or on `native_decide`'s trust in the compiler, fails here. Lean only
warns about `sorry`, and `lake build` succeeds with one.

SPDX-License-Identifier: MIT
-/
import Lean
import EntityPacket.PredictRotBound

open Lean Elab Command

elab "#assert_kernel_checked " declaration:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declaration
  let axioms ← liftCoreM <| collectAxioms name
  for forbidden in [``sorryAx, ``Lean.ofReduceBool, ``Lean.trustCompiler] do
    if axioms.contains forbidden then
      throwError "{name} rests on {forbidden}"
  logInfo m!"{name}: proved from {axioms.toList}"

#assert_kernel_checked EntityPacket.cordicVectoring_within
#assert_kernel_checked EntityPacket.cordicAtan2_vectoring_within
#assert_kernel_checked EntityPacket.cordicCosSinFold_within
#assert_kernel_checked EntityPacket.cordicRotation_within
#assert_kernel_checked EntityPacket.predictRot_atan2_within_guard
