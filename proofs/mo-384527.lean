import OMAStatements.S_mo_384527
import Mathlib

/-!
Evaluation preserves sums and powers. A sum of nonnegative squares vanishes exactly when each summand vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_384527.main := by
  intro m n P
  ext z
  simp only [Set.mem_ofPred_eq, map_sum, map_pow]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp
