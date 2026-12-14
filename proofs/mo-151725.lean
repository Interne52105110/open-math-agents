import OMAStatements.S_mo_151725
import Mathlib

/-!
Use symmetry of the real inner product to identify the translated kernel.
The second identity then follows from pointwise Fourier inversion.
-/

open OMA.S_mo_151725 MeasureTheory FourierTransform in
theorem OMA.solution : type_of% @OMA.S_mo_151725.main := by
  intro n a hc hi hf
  have hk (x y : E n) : kernel a x y = F2 a x (y - x) := by
    unfold kernel F2
    apply integral_congr_ae
    filter_upwards with ξ
    rw [real_inner_comm ξ (x - y), ← neg_sub y x, inner_neg_right]
    simp only [mul_neg, neg_mul]
  refine ⟨hk, ?_⟩
  intro x ξ
  have he : F2 a x = 𝓕 (a x) := by
    funext z
    rw [Real.fourier_eq']
    rfl
  have ht := hf x
  rw [he] at ht
  refine (congrFun ((hc x).fourierInv_fourier_eq (hi x) ht) ξ).symm.trans ?_
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with z
  rw [hk, add_sub_cancel_left, he, smul_eq_mul, mul_comm]
