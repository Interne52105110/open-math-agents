import OMAStatements.S_mo_381310
import Mathlib

/-!
A sum of two nonnegative reals vanishes exactly when both do, and `normSq z = 0` exactly when `z = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381310.main := by
  intro f g
  ext x
  simp only [Set.mem_ofPred_eq, OMA.S_mo_381310.detector, Complex.ofReal_eq_zero]
  rw [add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _),
    Complex.normSq_eq_zero, Complex.normSq_eq_zero]
