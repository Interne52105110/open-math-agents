import OMAStatements.S_mo_160646
import Mathlib

/-! The statement fails: the function vanishes at `0` and at `√3 - 2`, a root of `1 + 4 z + z ^ 2`
inside the unit disc, so no left inverse exists there. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160646.main) := by
  rintro ⟨g, hg⟩
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have h2 : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hz : ‖((Real.sqrt 3 - 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hval : OMA.S_mo_160646.liNegThree ((Real.sqrt 3 - 2 : ℝ) : ℂ) = 0 := by
    unfold OMA.S_mo_160646.liNegThree
    have hc : (1 : ℂ) + 4 * ((Real.sqrt 3 - 2 : ℝ) : ℂ) + ((Real.sqrt 3 - 2 : ℝ) : ℂ) ^ 2 = 0 := by
      have hr : (1 : ℝ) + 4 * (Real.sqrt 3 - 2) + (Real.sqrt 3 - 2) ^ 2 = 0 := by
        linear_combination hs
      exact_mod_cast hr
    rw [hc, mul_zero, zero_div]
  have h0 : OMA.S_mo_160646.liNegThree 0 = 0 := by
    unfold OMA.S_mo_160646.liNegThree
    rw [zero_mul, zero_div]
  have e1 := hg 0 (by rw [norm_zero]; exact one_pos)
  have e2 := hg _ hz
  rw [hval] at e2
  rw [h0] at e1
  have e3 : ((Real.sqrt 3 - 2 : ℝ) : ℂ) = 0 := e2.symm.trans e1
  have e4 : Real.sqrt 3 - 2 = 0 := by exact_mod_cast e3
  linarith
