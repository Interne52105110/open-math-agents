import OMAStatements.S_mo_322475
import Mathlib

/-!
Expand the deformed Jacobi sum by bilinearity.
The original Jacobi sum vanishes, leaving precisely the displayed terms.
-/

open OMA.S_mo_322475 in
theorem OMA.solution : type_of% @OMA.S_mo_322475.main := by
  intro R L _ _ _ b
  simp only [deformedBracket, lie_self, zero_add, lie_add, map_add]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  apply forall_congr'
  intro z
  apply iff_of_eq
  apply congrArg (fun a : L => a = 0)
  conv_rhs => rw [← zero_add (_ + _), ← lie_jacobi x y z]
  abel
