import OMAStatements.S_mo_80529
import Mathlib

/-!
Take f z = exp (1/z) and g z = 2 exp (1/z). Off 0 both are analytic and nonvanishing, and they have
the same logarithmic derivative, so all moments agree. They differ at every point z ≠ 0. Neither is
meromorphic at 0: z^n c exp (1/z) along real x → 0+ equals c exp (1/x) / (1/x)^n, which tends to
infinity, so it cannot be continuous at 0.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_80529.main := by
  have H : ∀ c : ℝ, 0 < c → ¬ MeromorphicAt (fun z : ℂ => (c : ℂ) * Complex.exp z⁻¹) 0 := by
    intro c hc hm
    obtain ⟨n, hn⟩ := hm
    have h1 : Tendsto (fun x : ℝ => ((x : ℂ) - 0) ^ n • ((c : ℂ) * Complex.exp (x : ℂ)⁻¹))
        (𝓝[>] 0) (𝓝 (((0 : ℂ) - 0) ^ n • ((c : ℂ) * Complex.exp (0 : ℂ)⁻¹))) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (hn.continuousAt.tendsto.comp (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero))
    have h2 := (Complex.continuous_re.tendsto _).comp h1
    have h3 : Tendsto (fun x : ℝ => c * (Real.exp x⁻¹ / x⁻¹ ^ n)) (𝓝[>] 0) atTop :=
      ((Real.tendsto_exp_div_pow_atTop n).comp tendsto_inv_nhdsGT_zero).const_mul_atTop hc
    have h4 : ∀ x : ℝ, x ∈ Set.Ioi (0 : ℝ) → c * (Real.exp x⁻¹ / x⁻¹ ^ n) =
        (((x : ℂ) - 0) ^ n • ((c : ℂ) * Complex.exp (x : ℂ)⁻¹)).re := by
      intro x _
      rw [sub_zero, smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_exp, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, inv_pow, div_inv_eq_mul]
      ring
    exact not_tendsto_nhds_of_tendsto_atTop (h3.congr' (eventually_nhdsWithin_of_forall h4)) _ h2
  have hl : ∀ z : ℂ, logDeriv (fun z => 2 * Complex.exp z⁻¹) z =
      logDeriv (fun z => Complex.exp z⁻¹) z := fun z => logDeriv_const_mul z 2 two_ne_zero
  refine ⟨fun z => Complex.exp z⁻¹, fun z => 2 * Complex.exp z⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨(analyticAt_inv hz).cexp', analyticAt_const.mul (analyticAt_inv hz).cexp',
      Complex.exp_ne_zero _, mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)⟩
  · simpa using H 1 one_pos
  · simpa using H 2 two_pos
  · intro h
    obtain ⟨z, hz⟩ := h.exists
    have hz' : Complex.exp z⁻¹ = 2 * Complex.exp z⁻¹ := hz
    exact Complex.exp_ne_zero z⁻¹ (by linear_combination -hz')
  · intro n r _
    simp only [OMA.S_mo_80529.moment, hl]
