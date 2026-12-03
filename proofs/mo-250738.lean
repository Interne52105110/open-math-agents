import OMAStatements.S_mo_250738
import Mathlib

/-!
(a) The integral against the sum of two Dirac masses is the sum of the two values, and
(u * 1) ^ 2 = (u * -1) ^ 2 = u ^ 2. (b) min 1 (u ^ 2) ≤ 1. (c) Split the integral along the
measurable set where |f| ≤ 1: there the truncated square is the square, and on the complement
it is the constant 1, whose integral is the measure of the complement.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_250738.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    rw [integral_add_measure (integrable_dirac enorm_lt_top) (integrable_dirac enorm_lt_top),
      integral_dirac, integral_dirac]
    simp only [mul_one, mul_neg_one, neg_sq]
    ring
  · intro u
    linarith [min_le_left 1 (u ^ 2)]
  · intro Ω _ μ f hf
    have hA : MeasurableSet {x | |f x| ≤ 1} := measurableSet_le hf.abs measurable_const
    have hB : MeasurableSet {x | 1 < |f x|} := measurableSet_lt measurable_const hf.abs
    have hc : {x | |f x| ≤ 1}ᶜ = {x | 1 < |f x|} := by
      rw [Set.compl_ofPred]
      simp only [not_le]
    rw [← lintegral_add_compl _ hA, hc]
    congr 1
    · apply setLIntegral_congr_fun hA
      intro x hx
      exact congrArg ENNReal.ofReal (min_eq_right ((sq_le_one_iff_abs_le_one (f x)).mpr hx))
    · refine (setLIntegral_congr_fun hB ?_).trans (setLIntegral_one _)
      intro x hx
      exact (congrArg ENNReal.ofReal
        (min_eq_left ((one_lt_sq_iff_one_lt_abs (f x)).mpr hx).le)).trans ENNReal.ofReal_one
