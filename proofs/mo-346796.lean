import OMAStatements.S_mo_346796
import Mathlib

/-!
Dilate the frequency variable. The Jacobian contributes three powers and the coordinate contributes one. A second dilation gives the norm integral, which bounds the convolution.
-/

open OMA.S_mo_346796 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_346796.main := by
  intro α t ha ht K j
  let E := EuclideanSpace ℝ (Fin 3)
  let r := t ^ (-(2 * α)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have dim : Module.finrank ℝ E = 3 := by simp [E]
  have ht' : t * r ^ (2 * α) = 1 := by
    unfold r
    rw [← Real.rpow_mul ht.le, neg_mul, inv_mul_cancel₀ (by positivity : 2 * α ≠ 0),
      Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']
  let F (s : ℝ) (x ξ : E) := Complex.I * (ξ j : ℂ) *
    Complex.exp (-((s * ‖ξ‖ ^ (2 * α) : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (inner ℝ ξ x : ℂ))
  have hs (x : E) : K t j x = (r : ℂ)^4 * K 1 j (r • x) := by
    have eq (ξ : E) : F t x (r • ξ) = (r : ℂ) * F 1 (r • x) ξ := by
      have e : t * ‖r • ξ‖ ^ (2 * α) = 1 * ‖ξ‖ ^ (2 * α) := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _),
          ← mul_assoc, ht']
      unfold F
      rw [e, real_inner_smul_left, real_inner_smul_right]
      rw [show (r • ξ) j = r * ξ j from rfl, Complex.ofReal_mul]
      ring
    have h := Measure.integral_comp_smul_of_nonneg volume (F t x) r (hR := hr.le)
    rw [dim] at h
    simp_rw [eq] at h
    rw [integral_const_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow] at h
    have h' := congrArg (fun z : ℂ => (r : ℂ)^3 * z) h
    rw [mul_inv_cancel_left₀ (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hr.ne'))] at h'
    change _ * (∫ ξ, F t x ξ) = (r : ℂ)^4 * (_ * ∫ ξ, F 1 (r • x) ξ)
    rw [← h']
    ring
  have hn (x : E) : ‖K t j x‖ = r^4 * ‖K 1 j (r • x)‖ := by
    rw [hs, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hL : (∫ x, ‖K t j x‖) = r * ∫ x, ‖K 1 j x‖ := by
    simp_rw [hn]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
      (fun x => ‖K 1 j x‖) r (hR := hr.le), dim, smul_eq_mul]
    field_simp
  refine ⟨hs, hL, ?_⟩
  intro φ M _ hφ hi x _
  have hi' : Integrable (fun y => ‖K t j y‖) := by
    simp_rw [hn]
    exact ((integrable_comp_smul_iff volume (fun y => ‖K 1 j y‖) hr.ne').mpr hi).const_mul _
  have hb := (hi'.comp_sub_left x).mul_const M
  refine (norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hφ y) (norm_nonneg _)
  · rw [integral_mul_const, integral_sub_left_eq_self (fun y => ‖K t j y‖) volume x, hL]
