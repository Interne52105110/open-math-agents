import OMAStatements.S_mo_362083
import Mathlib

/-!
exp(-log 2) = 1/2, so the exponent -2*(1/2-1) equals 1. The product is then
exp(-1+1) = exp 0, and exp is injective with -1+1 different from -2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have h1 : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2), one_div]
  have h2 : Real.exp (-(2 : ℝ) * (Real.exp (-Real.log 2) - 1)) = Real.exp 1 := by
    rw [h1]
    congr 1
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h2, ← Real.exp_add]
  intro h
  have := Real.exp_injective h
  norm_num at this
