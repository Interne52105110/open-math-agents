import OMAStatements.S_mo_216152

/-!
Let `r = exp (-c log a) > 0` (that is, `r = a ^ (-c)`) and take the exponential density
`f x = r exp (-r x)` on `(0, ∞)`.

* `f` is measurable, nonnegative, integrable, and `∫₀^∞ r exp (-r x) dx = ∫₀^∞ exp (-x) dx = 1`.
* The Mellin transform of `exp (-x)` is `Γ(s)` for `Re s > 0`, and it converges there. Rescaling
  the variable by `r` multiplies it by `r ^ (-s)`, and the factor `r` gives
  `r * r ^ (-s) * Γ(s) = exp (c log a (s - 1)) Γ(s) = a ^ (c (s - 1)) Γ(s)`.
-/

open MeasureTheory Set
open OMA.S_mo_216152

namespace MO216152

/-- The Gamma integrand `exp (-t)`, with complex values. -/
noncomputable def E (t : ℝ) : ℂ := ((Real.exp (-t) : ℝ) : ℂ)

theorem mellin_E (s : ℂ) (hs : 0 < s.re) : mellin E s = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral_eq_mellin]
  rfl

theorem conv_E (s : ℂ) (hs : 0 < s.re) : MellinConvergent E s := by
  have h := Complex.GammaIntegral_convergent hs
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  show ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) = (x : ℂ) ^ (s - 1) • E x
  rw [smul_eq_mul, mul_comm]
  rfl

end MO216152

open MO216152 in
theorem OMA.solution : type_of% @OMA.S_mo_216152.main := by
  intro a c ha
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = Real.exp (-(Real.log a * c)) := ⟨_, rfl⟩
  have hr : 0 < r := by
    rw [hr_def]
    exact Real.exp_pos _
  refine ⟨fun x => r * Real.exp (-(r * x)), ⟨?_, ?_, ?_, ?_⟩, fun s hs => ?_⟩
  · fun_prop
  · intro x _
    positivity
  · have h1 : IntegrableOn (fun x : ℝ => Real.exp (-(r * x))) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff (fun x => Real.exp (-x)) 0 hr).mpr
        (integrableOn_exp_neg_Ioi _)
    exact Integrable.const_mul h1 r
  · have h2 : ∫ x in Ioi (0 : ℝ), Real.exp (-(r * x))
        = r⁻¹ • ∫ x in Ioi (r * 0), Real.exp (-x) :=
      integral_comp_mul_left_Ioi (fun x => Real.exp (-x)) 0 hr
    rw [integral_const_mul, h2, mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one,
      mul_inv_cancel₀ hr.ne']
  · have hfun : (fun x : ℝ => ((r * Real.exp (-(r * x)) : ℝ) : ℂ))
        = fun t => (r : ℂ) • E (r * t) := by
      funext x
      rw [smul_eq_mul, E, Complex.ofReal_mul]
    rw [hfun]
    refine ⟨((MellinConvergent.comp_mul_left hr).mpr (conv_E s hs)).const_smul (r : ℂ), ?_⟩
    rw [mellin_const_smul, mellin_comp_mul_left E s hr, mellin_E s hs, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]
    congr 1
    have hrC : (r : ℂ) = Complex.exp (-((Real.log a : ℂ) * c)) := by
      rw [hr_def]
      push_cast
      rfl
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hlogr : Complex.log (r : ℂ) = -((Real.log a : ℂ) * c) := by
      rw [← Complex.ofReal_log hr.le, hr_def, Real.log_exp]
      push_cast
      rfl
    rw [Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero ha0, hlogr,
      ← Complex.ofReal_log ha.le, hrC, ← Complex.exp_add]
    congr 1
    ring
