import OMAStatements.S_mo_363035
import Mathlib

/-!
The statement is false. On `E = ℂ` take the smooth bounded 0-form `α z = sin ((Re z) ^ 2)`.
Its exterior derivative has norm `‖fderiv φ z‖ ≥ |2 Re z cos ((Re z) ^ 2)|`, which equals
`2 √(2πm)` at `z = √(2πm)`, so it is unbounded.
-/

open scoped ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363035.main) := by
  intro h
  have hφ : ContDiff ℝ ∞ (fun z : ℂ => ((Real.sin (z.re ^ 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp ((contDiff_id.pow 2).comp Complex.reCLM.contDiff))
  have hsmooth : ContDiff ℝ ∞ (fun z : ℂ =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) ((Real.sin (z.re ^ 2) : ℝ) : ℂ)) :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ ℂ (Fin 0)).contDiff.comp hφ
  obtain ⟨C, hC⟩ := h ℂ 0 _ hsmooth ⟨1, fun z => by
    rw [ContinuousAlternatingMap.norm_constOfIsEmpty, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _⟩
  have key : ∀ x : ℂ, |Real.cos (x.re ^ 2) * (2 * x.re)| ≤ C := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x.re) x.re := by
      simpa using hasDerivAt_pow 2 x.re
    have hg := h1.sin
    have hF : HasFDerivAt (fun z : ℂ => ((Real.sin (z.re ^ 2) : ℝ) : ℂ)) _ x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hg.hasFDerivAt.comp x Complex.reCLM.hasFDerivAt)
    have hv : fderiv ℝ (fun z : ℂ => ((Real.sin (z.re ^ 2) : ℝ) : ℂ)) x 1
        = ((Real.cos (x.re ^ 2) * (2 * x.re) : ℝ) : ℂ) := by
      rw [hF.fderiv]
      simp
    have h2 := (fderiv ℝ (fun z : ℂ => ((Real.sin (z.re ^ 2) : ℝ) : ℂ)) x).le_opNorm 1
    rw [hv, Complex.norm_real, Real.norm_eq_abs, norm_one, mul_one] at h2
    have h3 := hC x
    rw [extDeriv_constOfIsEmpty, ContinuousAlternatingMap.norm_ofSubsingleton] at h3
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (C ^ 2)
  have hpi := Real.pi_gt_three
  have hm0 : (0 : ℝ) ≤ (m : ℝ) * (2 * Real.pi) := by positivity
  have hlt : C ^ 2 < (m : ℝ) * (2 * Real.pi) := by nlinarith
  have hs := Real.lt_sqrt_of_sq_lt hlt
  have hk := key ((Real.sqrt ((m : ℝ) * (2 * Real.pi)) : ℝ) : ℂ)
  rw [Complex.ofReal_re, Real.sq_sqrt hm0, Real.cos_nat_mul_two_pi, one_mul,
    abs_of_nonneg (by positivity)] at hk
  have hs0 := Real.sqrt_nonneg ((m : ℝ) * (2 * Real.pi))
  linarith
