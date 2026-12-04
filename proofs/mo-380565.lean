import OMAStatements.S_mo_380565
import Mathlib

/-!
Let `b = a - r^2 / conj a`, a point of the open disc. On the circle `|z - a| = r` one has
`conj z * (z - a) = conj a * (z - b)`, so `f z / conj z = (z - b)⁻¹ * g z` with
`g z = (conj a)⁻¹ * (z - a) * f z` holomorphic on the closed disc. Cauchy's formula gives the
integral `2πi g b`, which is nonzero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_380565.main := by
  intro a r f hr hra hf hfb
  set b := a - (r : ℂ) ^ 2 / (starRingEnd ℂ) a with hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hra
    linarith
  have hapos : 0 < ‖a‖ := by linarith
  have hca0 : (starRingEnd ℂ) a ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr ha0
  have hca : (starRingEnd ℂ) a * ((starRingEnd ℂ) a)⁻¹ = 1 := mul_inv_cancel₀ hca0
  have hba : b - a = -((r : ℂ) ^ 2 / (starRingEnd ℂ) a) := by rw [hb]; ring
  have hnba : ‖b - a‖ = r ^ 2 / ‖a‖ := by
    rw [hba, norm_neg, norm_div, norm_pow, Complex.norm_conj, Complex.norm_of_nonneg hr.le]
  have hlt : r ^ 2 / ‖a‖ < r := by
    rw [div_lt_iff₀ hapos]
    nlinarith
  have hbmem : b ∈ Metric.ball a r := by
    rw [Metric.mem_ball, dist_eq_norm, hnba]
    exact hlt
  have hba0 : b - a ≠ 0 := by
    rw [hba, neg_ne_zero]
    exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')) hca0
  have heq : Set.EqOn (fun z => f z / (starRingEnd ℂ) z)
      (fun z => (z - b)⁻¹ • ((((starRingEnd ℂ) a)⁻¹ * (z - a)) * f z)) (Metric.sphere a r) := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_sub, norm_neg] at hz
      linarith
    have hcz : (starRingEnd ℂ) z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz0
    have hzb : z - b ≠ 0 := by
      intro h
      have : b = z := by linear_combination -h
      rw [this] at hnba
      linarith
    have hX : (z - b) * (z - b)⁻¹ = 1 := mul_inv_cancel₀ hzb
    have hs : (z - a) * (starRingEnd ℂ) (z - a) = (r : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, Complex.ofReal_pow]
    rw [map_sub] at hs
    have hpoly : (starRingEnd ℂ) z * (z - a) = (starRingEnd ℂ) a * (z - b) := by
      rw [hb]
      linear_combination hs - (r : ℂ) ^ 2 * hca
    simp only [smul_eq_mul]
    rw [div_eq_iff hcz]
    linear_combination (-((z - b)⁻¹ * ((starRingEnd ℂ) a)⁻¹ * f z)) * hpoly - f z * hX
      - f z * (z - b) * (z - b)⁻¹ * hca
  rw [circleIntegral.integral_congr hr.le heq]
  have hd : DiffContOnCl ℂ (fun z => (((starRingEnd ℂ) a)⁻¹ * (z - a)) * f z) (Metric.ball a r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball a hr.ne']
    intro z hz
    have := hf z hz
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  rw [hd.circleIntegral_sub_inv_smul hbmem]
  refine smul_ne_zero Complex.two_pi_I_ne_zero ?_
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero hca0) hba0) hfb
