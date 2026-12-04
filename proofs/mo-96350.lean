import OMAStatements.S_mo_96350
import Mathlib

/-!
The unit circle `M` is compact. Take `U = V = ℂ`, `f = 0` and `g z = (re z)² + (im z)² - 1`;
both are real analytic and vanish on `M`. A common extension `a` on an open `W ⊇ M` would give
`f = g` on `W`. But `W` contains a ball around `1`, hence a real point `1 + ε / 2` with `ε > 0`,
where `f = 0` and `g = (1 + ε / 2)² - 1 > 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_96350.main := by
  intro M
  have hM : M = Metric.sphere (0 : ℂ) 1 := rfl
  clear_value M
  subst hM
  refine ⟨isCompact_sphere 0 1, Set.univ, Set.univ, fun _ => 0,
    fun z => Complex.reCLM z * Complex.reCLM z + Complex.imCLM z * Complex.imCLM z - 1,
    isOpen_univ, isOpen_univ, fun _ _ => Or.inl trivial, analyticOnNhd_const, ?_,
    fun _ _ => rfl, ?_, ?_⟩
  · exact (((Complex.reCLM.analyticOnNhd _).mul (Complex.reCLM.analyticOnNhd _)).add
      ((Complex.imCLM.analyticOnNhd _).mul (Complex.imCLM.analyticOnNhd _))).sub
        analyticOnNhd_const
  · rintro z ⟨-, hz⟩
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    show z.re * z.re + z.im * z.im - 1 = 0
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz1]
    norm_num
  · rintro ⟨W, a, hW, hMW, haf, hag⟩
    have h1M : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 1 (hMW h1M)
    have hz : ((1 + ε / 2 : ℝ) : ℂ) ∈ W := by
      apply hball
      rw [Metric.mem_ball, Complex.dist_eq]
      have h2 : ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h2, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have e1 := haf ⟨hz, Set.mem_univ _⟩
    have e2 := hag ⟨hz, Set.mem_univ _⟩
    rw [e1] at e2
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofReal_re,
      Complex.ofReal_im] at e2
    nlinarith [mul_pos hε hε]
