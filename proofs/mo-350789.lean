import OMAStatements.S_mo_350789
import Mathlib

/-!
Identify the Mellin transform with the entire completed L-function.
Cauchy's formula multiplies each derivative by a nonzero constant.
-/

open OMA.S_mo_350789 in
theorem OMA.solution : type_of% @OMA.S_mo_350789.main := by
  intro Γ _ k hk F _ _ f R hR r
  apply forall_congr'
  intro n
  apply forall_congr'
  intro _
  unfold moment
  rw [← CuspForm.Λ_eq_mellin hk f,
    DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hR n
      (CuspForm.differentiable_Λ hk f).differentiableOn]
  have hn : (2 * (Real.pi : ℂ) * Complex.I / n.factorial) ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      (by exact_mod_cast Nat.factorial_ne_zero n)
  rw [smul_eq_mul, mul_eq_zero, or_iff_right hn]
