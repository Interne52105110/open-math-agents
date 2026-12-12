import OMAStatements.S_mo_280467
import Mathlib

/-!
The real spectrum of a star square is nonnegative, so it excludes negative one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_280467.main := by
  intro A _ a
  have h : (-1 : ℝ) ∉ spectrum ℝ (star a * a) :=
    fun hm => (by norm_num : ¬ (0 : ℝ) ≤ -1) (spectrum_star_mul_self_nonneg _ hm)
  rw [spectrum.notMem_iff, map_neg, map_one,
    show -(1 : A) - star a * a = -(1 + star a * a) by abel, IsUnit.neg_iff] at h
  exact h
