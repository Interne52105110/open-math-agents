import OMAStatements.S_mo_452599
import Mathlib

/-!
Cycle the trace to cancel the conjugating matrices. The adjoint gives the
inverse, and each diagonal entry has norm at most one.
-/

open OMA.S_mo_452599 in
theorem OMA.solution : type_of% @OMA.S_mo_452599.main := by
  intro n U V
  refine ⟨?_, Matrix.trace_conjTranspose U.val, ?_⟩
  · change Matrix.trace (V.val * U.val * star V.val) = Matrix.trace U.val
    rw [Matrix.trace_mul_cycle, V.property.1, one_mul]
  · change ‖∑ i, U.val i i‖ ≤ (n : ℝ)
    calc
      _ ≤ ∑ i, ‖U.val i i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary U.property i i
      _ = _ := by simp
