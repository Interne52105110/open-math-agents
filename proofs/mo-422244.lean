import OMAStatements.S_mo_422244
import Mathlib

/-!
All parts are explicit calculus. Derivatives are assembled from `exp (I κ x)`, `x⁻¹` and
`(√x)⁻¹` (whose derivative is `-(√x)⁻³/2`); the differential identities then follow from
`I^2 = -1`, `r * r⁻¹ = 1` and `r⁻¹ = (√r)⁻¹ (√r)⁻¹`. The limits reduce to continuity at `0` and
to `‖exp (I t)‖ = 1` with `r⁻¹ → 0`. The Frobenius coefficient identities are ring identities
modulo `(m + 1)(m + 1)⁻¹ = 1`, and the bounds follow by induction.
-/

open OMA.S_mo_422244 in
theorem OMA.solution : type_of% @OMA.S_mo_422244.main := by
  have hEd : ∀ κ r : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (Complex.I * (κ : ℂ))) r := by
    intro κ r
    have h1 : HasDerivAt (fun x : ℝ => ((κ * x : ℝ) : ℂ)) (κ : ℂ) r := by
      have h := ((hasDerivAt_id' r).const_mul κ).ofReal_comp
      rwa [mul_one] at h
    exact (h1.const_mul Complex.I).cexp
  have hEn : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 :=
    fun x => Complex.norm_exp_I_mul_ofReal x
  have hS : ∀ r : ℝ, r ≠ 0 →
      HasDerivAt (fun x : ℝ => (x : ℂ)⁻¹) (-((r : ℂ)⁻¹ * (r : ℂ)⁻¹)) r := by
    intro r hr
    have h := (hasDerivAt_inv hr).ofReal_comp
    push_cast at h
    exact h.congr_deriv (by ring)
  have hW : ∀ r : ℝ, 0 < r → HasDerivAt (fun x : ℝ => ((Real.sqrt x : ℝ) : ℂ)⁻¹)
      (-(((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹) / 2)
      r := by
    intro r hr
    have h := ((Real.hasDerivAt_sqrt hr.ne').fun_inv (Real.sqrt_ne_zero'.mpr hr)).ofReal_comp
    push_cast at h
    exact h.congr_deriv (by ring)
  have hW2 : ∀ r : ℝ, 0 < r → HasDerivAt (fun x : ℝ => -(((Real.sqrt x : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt x : ℝ) : ℂ)⁻¹ * ((Real.sqrt x : ℝ) : ℂ)⁻¹) / 2)
      (3 * ((Real.sqrt r : ℝ) : ℂ)⁻¹ ^ 5 / 4) r := by
    intro r hr
    exact ((((hW r hr).fun_mul (hW r hr)).fun_mul (hW r hr)).fun_neg.div_const 2).congr_deriv
      (by ring)
  have hFr : ∀ (κ : ℝ) (c : ℂ) (x : ℝ), green2DFar κ c x =
      c * Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) * ((Real.sqrt x : ℝ) : ℂ)⁻¹ :=
    fun _ _ _ => div_eq_mul_inv _ _
  have hF : ∀ (κ : ℝ) (c : ℂ) (r : ℝ), 0 < r → HasDerivAt (green2DFar κ c)
      (c * (Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (Complex.I * (κ : ℂ))) *
        ((Real.sqrt r : ℝ) : ℂ)⁻¹ + c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
        (-(((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹) / 2))
      r := by
    intro κ c r hr
    rw [funext (hFr κ c)]
    exact (((hEd κ r).const_mul c).fun_mul (hW r hr)).congr_deriv (by ring)
  have hF2 : ∀ (κ : ℝ) (c : ℂ) (r : ℝ), 0 < r → HasDerivAt
      (fun x : ℝ => c * (Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) * (Complex.I * (κ : ℂ))) *
        ((Real.sqrt x : ℝ) : ℂ)⁻¹ + c * Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) *
        (-(((Real.sqrt x : ℝ) : ℂ)⁻¹ * ((Real.sqrt x : ℝ) : ℂ)⁻¹ * ((Real.sqrt x : ℝ) : ℂ)⁻¹) / 2))
      (c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
        (Complex.I * κ * (Complex.I * κ) * ((Real.sqrt r : ℝ) : ℂ)⁻¹ -
          Complex.I * κ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ ^ 3 + 3 * ((Real.sqrt r : ℝ) : ℂ)⁻¹ ^ 5 / 4))
      r := by
    intro κ c r hr
    exact (((((hEd κ r).mul_const (Complex.I * (κ : ℂ))).const_mul c).fun_mul (hW r hr)).fun_add
      (((hEd κ r).const_mul c).fun_mul (hW2 r hr))).congr_deriv (by ring)
  have hsq : ∀ r : ℝ, 0 < r → ((Real.sqrt r : ℝ) : ℂ) ≠ 0 ∧
      (r : ℂ)⁻¹ = ((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ := by
    intro r hr
    refine ⟨Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hr), ?_⟩
    have hq : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
    rw [← hq, mul_inv]
  have hπ0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hA : ∀ m : ℕ, |besselJ0Coeff m| ≤ 1 / (4 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp [besselJ0Coeff]
    | succ n ih =>
      rw [le_div_iff₀ (by positivity)] at ih
      rw [besselJ0Coeff, abs_div, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 4 * ((n + 1 : ℕ) : ℝ) ^ 2),
        div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      rw [pow_succ]
      nlinarith [ih, sq_nonneg (n : ℝ), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hH : ∀ m : ℕ, 0 ≤ harmonicNum m ∧ harmonicNum m ≤ m := by
    intro m
    induction m with
    | zero => simp [harmonicNum]
    | succ n ih =>
      rw [harmonicNum]
      push_cast
      obtain ⟨h0, h1⟩ := ih
      have h2 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      constructor <;> linarith
  refine ⟨?_, ⟨⟨by norm_num, by norm_num⟩, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- Part 1
    intro κ
    have hGr : ∀ x : ℝ, green3D κ x =
        Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) * (x : ℂ)⁻¹ / (4 * (Real.pi : ℂ)) := by
      intro x
      simp only [green3D]
      ring
    obtain ⟨dG3, hdG3⟩ : ∃ f : ℝ → ℂ, ∀ x, f x =
        (Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) * (Complex.I * (κ : ℂ)) * (x : ℂ)⁻¹ +
          Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) * -((x : ℂ)⁻¹ * (x : ℂ)⁻¹)) /
          (4 * (Real.pi : ℂ)) := ⟨_, fun _ => rfl⟩
    obtain ⟨d2G3, hd2G3⟩ : ∃ f : ℝ → ℂ, ∀ x, f x =
        Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) *
          (Complex.I * κ * (Complex.I * κ) * (x : ℂ)⁻¹ -
            2 * (Complex.I * κ) * (x : ℂ)⁻¹ * (x : ℂ)⁻¹ +
            2 * (x : ℂ)⁻¹ * (x : ℂ)⁻¹ * (x : ℂ)⁻¹) / (4 * (Real.pi : ℂ)) := ⟨_, fun _ => rfl⟩
    refine ⟨dG3, d2G3, fun r hr => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [funext hGr, hdG3 r]
      exact (((hEd κ r).fun_mul (hS r hr.ne')).div_const (4 * (Real.pi : ℂ))).congr_deriv (by ring)
    · rw [funext hdG3, hd2G3 r]
      exact (((((hEd κ r).mul_const (Complex.I * (κ : ℂ))).fun_mul (hS r hr.ne')).fun_add
        ((hEd κ r).fun_mul ((hS r hr.ne').fun_mul (hS r hr.ne')).fun_neg)).div_const
          (4 * (Real.pi : ℂ))).congr_deriv (by ring)
    · rw [hd2G3 r, hdG3 r, hGr r, Complex.ofReal_pow]
      linear_combination (Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (κ : ℂ) ^ 2 *
        (r : ℂ)⁻¹ / (4 * (Real.pi : ℂ))) * Complex.I_sq
    · have hg : Filter.Tendsto (fun x : ℝ => Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) *
          (1 - Complex.I * (κ : ℂ) * (x : ℂ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hc : Continuous (fun x : ℝ => Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) *
            (1 - Complex.I * (κ : ℂ) * (x : ℂ))) := by fun_prop
        have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using h
      refine hg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'
      have hu : (x : ℂ) * (x : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hx0
      have hv : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hπ0
      have key : Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) *
          (1 - Complex.I * (κ : ℂ) * (x : ℂ)) =
          -(4 * (Real.pi : ℂ) * ((x ^ 2 : ℝ) : ℂ)) * dG3 x := by
        rw [hdG3 x, Complex.ofReal_pow]
        linear_combination
          (Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) * (Complex.I * κ) * x *
              ((x : ℂ) * (x : ℂ)⁻¹) -
            Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) * ((x : ℂ) * (x : ℂ)⁻¹) ^ 2) * hv +
          (Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) * (Complex.I * κ) * x -
            Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) * ((x : ℂ) * (x : ℂ)⁻¹ + 1)) * hu
      exact key
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Filter.Tendsto (fun x : ℝ => x⁻¹ / (4 * Real.pi)) Filter.atTop (nhds 0) := by
        simpa using tendsto_inv_atTop_zero.div_const (4 * Real.pi)
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      have hu : (x : ℂ) * (x : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hx0
      have hcast : ((x⁻¹ / (4 * Real.pi) : ℝ) : ℂ) = (x : ℂ)⁻¹ / (4 * (Real.pi : ℂ)) := by simp
      have hval : (x : ℂ) * (dG3 x - Complex.I * (κ : ℂ) * green3D κ x) =
          -(Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) * ((x⁻¹ / (4 * Real.pi) : ℝ) : ℂ)) := by
        rw [hdG3 x, hGr x, hcast]
        linear_combination (-Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)) * (x : ℂ)⁻¹ /
          (4 * (Real.pi : ℂ))) * hu
      have hn : ‖(x : ℂ) * (dG3 x - Complex.I * (κ : ℂ) * green3D κ x)‖ =
          x⁻¹ / (4 * Real.pi) := by
        rw [hval, norm_neg, norm_mul, hEn, one_mul, Complex.norm_of_nonneg (by positivity)]
      exact hn.symm
  · -- Part 2
    intro κ c hc
    refine ⟨fun r => c * (Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (Complex.I * (κ : ℂ))) *
        ((Real.sqrt r : ℝ) : ℂ)⁻¹ + c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
        (-(((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹) / 2),
      fun r => c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
        (Complex.I * κ * (Complex.I * κ) * ((Real.sqrt r : ℝ) : ℂ)⁻¹ -
          Complex.I * κ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ ^ 3 + 3 * ((Real.sqrt r : ℝ) : ℂ)⁻¹ ^ 5 / 4),
      fun r hr => ?_⟩
    obtain ⟨hq0, hρ1⟩ := hsq r hr
    have heq : c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
        (Complex.I * κ * (Complex.I * κ) * ((Real.sqrt r : ℝ) : ℂ)⁻¹ -
          Complex.I * κ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ ^ 3 + 3 * ((Real.sqrt r : ℝ) : ℂ)⁻¹ ^ 5 / 4) +
        (1 / (r : ℂ)) * (c * (Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
          (Complex.I * (κ : ℂ))) * ((Real.sqrt r : ℝ) : ℂ)⁻¹ +
          c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (-(((Real.sqrt r : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹) / 2)) +
        ((κ ^ 2 : ℝ) : ℂ) * green2DFar κ c r =
        (1 / (4 * ((r ^ 2 : ℝ) : ℂ))) * green2DFar κ c r := by
      rw [hFr, Complex.ofReal_pow, Complex.ofReal_pow]
      linear_combination (c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
          ((Real.sqrt r : ℝ) : ℂ)⁻¹ * (κ : ℂ) ^ 2) * Complex.I_sq +
        (c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
            (Complex.I * κ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ - ((Real.sqrt r : ℝ) : ℂ)⁻¹ ^ 3 / 2) -
          c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * ((Real.sqrt r : ℝ) : ℂ)⁻¹ *
            ((r : ℂ)⁻¹ + ((Real.sqrt r : ℝ) : ℂ)⁻¹ ^ 2) / 4) * hρ1
    have hu0 : green2DFar κ c r ≠ 0 := by
      rw [hFr]
      exact mul_ne_zero (mul_ne_zero hc (Complex.exp_ne_zero _)) (inv_ne_zero hq0)
    have h4 : (1 / (4 * ((r ^ 2 : ℝ) : ℂ))) ≠ 0 := by
      have hr2 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      exact one_div_ne_zero (mul_ne_zero (by norm_num) hr2)
    exact ⟨hF κ c r hr, hF2 κ c r hr, heq, fun h => mul_ne_zero h4 hu0 (heq.symm.trans h)⟩
  · -- Part 3, Laplace
    intro r hr
    refine ⟨?_, ?_, by ring, ?_⟩
    · exact ((Real.hasDerivAt_log hr.ne').fun_neg.div_const (2 * Real.pi)).congr_deriv (by ring)
    · have h := (((hasDerivAt_id' r).const_mul (2 * Real.pi)).fun_inv (by positivity)).fun_neg
      have hf : (fun x : ℝ => -(1 / (2 * Real.pi * x))) = fun x => -(2 * Real.pi * x)⁻¹ := by
        funext x
        rw [one_div]
      rw [hf]
      exact h.congr_deriv (by field_simp)
    · rw [neg_mul_neg, mul_one_div_cancel (by positivity)]
  · -- Part 3, Hankel
    intro κ γ r hκ hr
    have h1 : HasDerivAt (fun x : ℝ => κ * x / 2) (κ * 1 / 2) r :=
      ((hasDerivAt_id' r).const_mul κ).div_const 2
    have h2 := ((h1.log (by positivity)).add_const γ).const_mul (2 / Real.pi)
    have h3 := ((h2.ofReal_comp.const_mul Complex.I).const_add 1).const_mul (Complex.I / 4)
    refine ⟨_, h3, ?_⟩
    have hκ0 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    push_cast
    have h4 : (2 * (Real.pi : ℂ) * r) * (2 / Real.pi * ((κ * 1 / 2) / (κ * r / 2))) =
        4 * ((Real.pi : ℂ) / Real.pi) * ((κ : ℂ) / κ) * ((r : ℂ) / r) := by ring
    rw [div_self hπ0, div_self hκ0, div_self hr0, mul_one, mul_one, mul_one] at h4
    linear_combination (-Complex.I ^ 2 / 4) * h4 - Complex.I_sq
  · -- Part 4
    intro m
    have hz : ((m : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have hY : (4 * ((m : ℝ) + 1) ^ 2) * (4 * ((m : ℝ) + 1) ^ 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (by positivity)
    refine ⟨?_, ?_, hA m, ?_⟩
    · simp only [besselJ0Coeff]
      push_cast
      linear_combination (-besselJ0Coeff m) * hY
    · simp only [neumannS0Coeff, harmonicNum, besselJ0Coeff]
      push_cast
      linear_combination (besselJ0Coeff m * harmonicNum m) * hY +
        (4 * besselJ0Coeff m * ((m : ℝ) + 1) * (4 * ((m : ℝ) + 1) ^ 2)⁻¹) * hz
    · rw [neumannS0Coeff, abs_mul, abs_neg, abs_of_nonneg (hH m).1]
      exact (mul_le_mul (hA m) (hH m).2 (hH m).1 (by positivity)).trans (le_of_eq (by ring))
  · -- Part 5
    intro κ c hκ
    refine ⟨fun r => c * (Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (Complex.I * (κ : ℂ))) *
        ((Real.sqrt r : ℝ) : ℂ)⁻¹ + c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
        (-(((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹) / 2),
      fun r => c * (Complex.exp (Complex.I * ((-κ * r : ℝ) : ℂ)) *
        (Complex.I * ((-κ : ℝ) : ℂ))) * ((Real.sqrt r : ℝ) : ℂ)⁻¹ +
        c * Complex.exp (Complex.I * ((-κ * r : ℝ) : ℂ)) *
        (-(((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹) / 2),
      fun r hr => ⟨hF κ c r hr, hF (-κ) c r hr⟩, ?_, ?_⟩
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Filter.Tendsto (fun x : ℝ => ‖c‖ * (x⁻¹ / 2)) Filter.atTop (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.div_const 2).const_mul ‖c‖
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with r hr
      obtain ⟨hq0, hρ1⟩ := hsq r hr
      have hqω : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hq0
      have hcast : ((r⁻¹ / 2 : ℝ) : ℂ) = (r : ℂ)⁻¹ / 2 := by simp
      have hval : ((Real.sqrt r : ℝ) : ℂ) *
          (c * (Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (Complex.I * (κ : ℂ))) *
            ((Real.sqrt r : ℝ) : ℂ)⁻¹ + c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
            (-(((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt r : ℝ) : ℂ)⁻¹) / 2) -
            Complex.I * (κ : ℂ) * green2DFar κ c r) =
          -(c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ))) * ((r⁻¹ / 2 : ℝ) : ℂ) := by
        rw [hFr, hcast]
        linear_combination (-c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
            ((Real.sqrt r : ℝ) : ℂ)⁻¹ ^ 2 / 2) * hqω +
          (c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) / 2) * hρ1
      have hn : ‖((Real.sqrt r : ℝ) : ℂ) *
          (c * (Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (Complex.I * (κ : ℂ))) *
            ((Real.sqrt r : ℝ) : ℂ)⁻¹ + c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
            (-(((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt r : ℝ) : ℂ)⁻¹) / 2) -
            Complex.I * (κ : ℂ) * green2DFar κ c r)‖ = ‖c‖ * (r⁻¹ / 2) := by
        rw [hval, norm_mul, norm_neg, norm_mul, hEn, mul_one,
          Complex.norm_of_nonneg (by positivity)]
      exact hn.symm
    · intro hc
      refine ⟨1, one_pos, fun r hr1 => ?_⟩
      have hr : 0 < r := by linarith
      obtain ⟨hq0, hρ1⟩ := hsq r hr
      have hqω : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hq0
      have hcast : ((r⁻¹ / 2 : ℝ) : ℂ) = (r : ℂ)⁻¹ / 2 := by simp
      have hval : ((Real.sqrt r : ℝ) : ℂ) *
          (c * (Complex.exp (Complex.I * ((-κ * r : ℝ) : ℂ)) * (Complex.I * ((-κ : ℝ) : ℂ))) *
            ((Real.sqrt r : ℝ) : ℂ)⁻¹ + c * Complex.exp (Complex.I * ((-κ * r : ℝ) : ℂ)) *
            (-(((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt r : ℝ) : ℂ)⁻¹) / 2) -
            Complex.I * (κ : ℂ) * green2DFar (-κ) c r) =
          -(c * Complex.exp (Complex.I * ((-κ * r : ℝ) : ℂ))) *
            (2 * Complex.I * (κ : ℂ) + ((r⁻¹ / 2 : ℝ) : ℂ)) := by
        rw [hFr, hcast, Complex.ofReal_neg]
        linear_combination (-2 * Complex.I * κ * c * Complex.exp (Complex.I * ((-κ * r : ℝ) : ℂ)) -
            c * Complex.exp (Complex.I * ((-κ * r : ℝ) : ℂ)) *
              ((Real.sqrt r : ℝ) : ℂ)⁻¹ ^ 2 / 2) * hqω +
          (c * Complex.exp (Complex.I * ((-κ * r : ℝ) : ℂ)) / 2) * hρ1
      have hn : ‖((Real.sqrt r : ℝ) : ℂ) *
          (c * (Complex.exp (Complex.I * ((-κ * r : ℝ) : ℂ)) * (Complex.I * ((-κ : ℝ) : ℂ))) *
            ((Real.sqrt r : ℝ) : ℂ)⁻¹ + c * Complex.exp (Complex.I * ((-κ * r : ℝ) : ℂ)) *
            (-(((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt r : ℝ) : ℂ)⁻¹) / 2) -
            Complex.I * (κ : ℂ) * green2DFar (-κ) c r)‖ =
          ‖c‖ * ‖2 * Complex.I * (κ : ℂ) + ((r⁻¹ / 2 : ℝ) : ℂ)‖ := by
        rw [hval, norm_mul, norm_neg, norm_mul, hEn, mul_one]
      have him : (2 * Complex.I * (κ : ℂ) + ((r⁻¹ / 2 : ℝ) : ℂ)).im = 2 * κ := by simp
      have hz := Complex.abs_im_le_norm (2 * Complex.I * (κ : ℂ) + ((r⁻¹ / 2 : ℝ) : ℂ))
      rw [him, abs_of_pos (by linarith)] at hz
      calc κ * ‖c‖ ≤ ‖c‖ * ‖2 * Complex.I * (κ : ℂ) + ((r⁻¹ / 2 : ℝ) : ℂ)‖ := by
            nlinarith [norm_nonneg c]
        _ = _ := hn.symm
