import OMAStatements.S_mo_295675
import Mathlib

/-!
Apply the Kronecker identities and cyclicity. The Gram matrix
is positive semidefinite, so its trace is real and nonnegative.
-/

open Matrix in
open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_295675.main := by
  intro m n _ _ _ _ A B X Y
  have h := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg
  exact ⟨trace_kronecker A B, conjTranspose_kronecker A B, trace_mul_comm X Y,
    h.1, h.2.symm, trace_conjTranspose_mul_self_eq_zero_iff⟩
