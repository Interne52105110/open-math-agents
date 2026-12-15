import OMAStatements.S_mo_453792
import Mathlib

/-!
Square the integration variable. The Gaussian under x ↦ x - 1/x
has two equal contributions from the Jacobian by inversion.
-/

open MeasureTheory Set Real in
theorem OMA.solution : type_of% @OMA.S_mo_453792.main := by
  intro z hz
  let u := fun x : ℝ => x - x⁻¹
  let g := fun t : ℝ => exp (-(z / 2) * t ^ 2)
  let f := fun x : ℝ => g (u x)
  let k := fun x : ℝ => (x ^ 2)⁻¹ * f x
  have hm : StrictMonoOn u (Ioi 0) := by
    intro x hx y _ h
    exact sub_lt_sub h (by simpa only [one_div] using
      one_div_lt_one_div_of_lt (mem_Ioi.mp hx) h)
  have hu : u '' Ioi 0 = univ := by
    apply eq_univ_of_forall
    intro t
    let a := √(t ^ 2 + 4)
    have ha : a ^ 2 = t ^ 2 + 4 := sq_sqrt (by positivity)
    have hp : 0 < t + a := by
      have hn : 0 ≤ a := sqrt_nonneg _
      nlinarith
    refine ⟨(t + a) / 2, half_pos hp, ?_⟩
    unfold u
    field_simp
    nlinarith
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt u (1 - -(x ^ 2)⁻¹) (Ioi 0) x :=
    fun x hx => ((hasDerivAt_id' x).sub (hasDerivAt_inv (mem_Ioi.mp hx).ne')).hasDerivWithinAt
  have he : (∫ x in Ioi 0, f x + k x) = √(π / (z / 2)) := by
    have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hm.injOn g
    rw [hu, setIntegral_univ] at e
    rw [← integral_gaussian]
    change _ = ∫ x, g x
    rw [e]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    dsimp only
    rw [sub_neg_eq_add, abs_of_pos (show 0 < 1 + (x ^ 2)⁻¹ by positivity),
      smul_eq_mul, add_mul, one_mul]
  have hs : IntegrableOn (fun x => f x + k x) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [he]
    positivity
  have hf : IntegrableOn f (Ioi 0) := by
    refine Integrable.mono_nonneg hs (by unfold f g u; fun_prop) ?_ ?_
    · exact ae_of_all _ fun x => (exp_pos _).le
    · exact ae_of_all _ fun x => le_add_of_nonneg_right (by unfold k f g; positivity)
  have hk : IntegrableOn k (Ioi 0) := by
    refine Integrable.mono_nonneg hs (by unfold k f g u; fun_prop) ?_ ?_
    · exact ae_of_all _ fun x => by unfold k f g; positivity
    · exact ae_of_all _ fun x => le_add_of_nonneg_left (exp_pos _).le
  have ek : (∫ x in Ioi 0, k x) = ∫ x in Ioi 0, f x := by
    rw [← integral_comp_rpow_Ioi f (by norm_num : (-1 : ℝ) ≠ 0)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have h : 0 < x := hx
    have ef : f x⁻¹ = f x := by
      unfold f g u
      rw [inv_inv, sub_sq_comm]
    dsimp only
    rw [smul_eq_mul, show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg h.le,
      Real.rpow_two, Real.rpow_neg_one, ef, abs_neg, abs_one, one_mul]
  rw [integral_add hf hk, ek, ← two_mul] at he
  let F := fun y : ℝ => exp (-(y + y⁻¹) * z / 2) * y ^ (-(1 / 2 : ℝ))
  have eF : (∫ y in Ioi 0, F y) = (2 * ∫ x in Ioi 0, f x) * exp (-z) := by
    rw [← integral_comp_rpow_Ioi F (by norm_num : (2 : ℝ) ≠ 0),
      ← integral_const_mul, ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have h : 0 < x := hx
    dsimp only [F, f, g, u]
    rw [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, ← Real.rpow_mul h.le, show (2 : ℝ) * -(1 / 2) = -1 by norm_num,
      Real.rpow_neg_one, Real.rpow_two]
    have ex : -(x ^ 2 + (x ^ 2)⁻¹) * z / 2 = -(z / 2) * (x - x⁻¹) ^ 2 + -z := by
      field_simp
      ring
    rw [ex, exp_add]
    linear_combination 2 * exp (-(z / 2) * (x - x⁻¹) ^ 2) * exp (-z) * (mul_inv_cancel₀ h.ne')
  change 1 / 2 * (∫ y in Ioi 0, F y) = _
  have es : √(π / (z / 2)) = 2 * √(π / (2 * z)) := by
    rw [show π / (z / 2) = 2 ^ 2 * (π / (2 * z)) by field_simp,
      sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  rw [eF, he, es]
  ring
