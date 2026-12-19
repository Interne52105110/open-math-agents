import OMAStatements.S_mo_478904
import Mathlib

/-!
A stabilizer of tau forces the weight six form to vanish. The discriminant
identity then makes the two arguments equal. The quotient is zero or one,
while the right side has nonzero imaginary part.
-/

open UpperHalfPlane ModularForm MatrixGroups in
open OMA.S_mo_478904 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478904.main) := by
  intro h
  let γ : SL(2, ℤ) := ⟨!![1, -1; 2, -1], by norm_num [Matrix.det_fin_two]⟩
  have hd : denom γ tau = Complex.I := by
    rw [ModularGroup.denom_apply]
    norm_num [γ, tau]
    ring
  have hn : num γ tau = (tau : ℂ) - 1 := by
    change (↑(γ 0 0) : ℂ) * (tau : ℂ) + ↑(γ 0 1) = _
    norm_num [γ, sub_eq_add_neg]
  have hf : (γ : GL (Fin 2) ℝ) • tau = tau := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos (by simp), hd, hn, div_eq_iff Complex.I_ne_zero]
    change (1 + Complex.I) / 2 - 1 = (1 + Complex.I) / 2 * Complex.I
    linear_combination -Complex.I_sq / 2
  have hg : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have he := SlashInvariantForm.slash_action_eqn'' E₆ hg tau
  rw [hf, hd, show Complex.I ^ (6 : ℤ) = -1 by
    norm_num [show Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 by ring, Complex.I_sq]] at he
  have hz : E₆ tau = 0 := by linear_combination he / 2
  have hj : j₁A tau = 1728 := by
    unfold j₁A
    rw [div_pow, ← pow_mul]
    change E₄ tau ^ 3 / discriminant tau = _
    rw [div_eq_iff (discriminant_ne_zero tau), discriminant_eq_E₄_cube_sub_E₆_sq, hz]
    ring
  have ha : alpha₁ tau = 1 / 2 := by
    unfold alpha₁
    rw [hj, div_self (by norm_num : (1728 : ℂ) ≠ 0), sub_self,
      Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0), sub_zero]
  rw [ha, show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] at h
  by_cases hu : F (1 / 2) = 0
  · rw [hu, div_zero] at h
    norm_num [tau, pow_two, Complex.ext_iff, Complex.div_re, Complex.div_im,
      Complex.mul_im, Complex.mul_re, Complex.normSq_apply] at h
  · rw [div_self hu] at h
    norm_num [tau, pow_two, Complex.ext_iff, Complex.div_re, Complex.div_im,
      Complex.mul_im, Complex.mul_re, Complex.normSq_apply] at h
