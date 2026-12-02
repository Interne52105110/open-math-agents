import OMAStatements.S_mo_374265
import Mathlib

/-!
On the imaginary axis (1 + z²).re = 1 - (im z)², so S is the open segment |im z| < 1 of the axis.
Its closure is the closed segment: that set is closed and contains S, and each of its points
y i is the limit of r y i ∈ S as r → 1⁻. The closed segment is closed and bounded, hence compact,
and there u z = (re z)² - (im z)² = -(im z)² ≤ 0 = u 0, with u (i/2) = -1/4 ≠ 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_374265.main := by
  have hre : ∀ z : ℂ, z.re = 0 → (1 + z ^ 2).re = 1 - z.im ^ 2 := by
    intro z hz
    rw [Complex.add_re, Complex.one_re, sq, Complex.mul_re, hz]
    ring
  have hu : ∀ z : ℂ, OMA.S_mo_374265.u z = z.re ^ 2 - z.im ^ 2 := by
    intro z
    show (z ^ 2).re = _
    rw [sq, Complex.mul_re]
    ring
  have hu0 : OMA.S_mo_374265.u 0 = 0 := by
    rw [hu, Complex.zero_re, Complex.zero_im]
    ring
  have hS : OMA.S_mo_374265.S = {z : ℂ | z.re = 0 ∧ |z.im| < 1} := by
    ext z
    show (z.re = 0 ∧ (1 + z ^ 2).re > 0) ↔ (z.re = 0 ∧ |z.im| < 1)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [hre z h1] at h2
      rw [← sq_lt_one_iff_abs_lt_one]
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [hre z h1]
      have := (sq_lt_one_iff_abs_lt_one z.im).mpr h2
      linarith
  have hTc : IsClosed {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} :=
    (isClosed_eq Complex.continuous_re continuous_const).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hcl : closure OMA.S_mo_374265.S = {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} := by
    apply Set.Subset.antisymm
    · apply closure_minimal _ hTc
      rw [hS]
      rintro z ⟨h1, h2⟩
      exact ⟨h1, h2.le⟩
    · rintro z ⟨h1, h2⟩
      have hz : z = ((z.im : ℝ) : ℂ) * Complex.I := by
        have := Complex.re_add_im z
        rw [h1, Complex.ofReal_zero, zero_add] at this
        exact this.symm
      have hc : Continuous fun r : ℝ => ((r * z.im : ℝ) : ℂ) * Complex.I :=
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
          continuous_const
      have ht : Filter.Tendsto (fun r : ℝ => ((r * z.im : ℝ) : ℂ) * Complex.I)
          (nhdsWithin 1 (Set.Iio 1)) (nhds z) := by
        have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
        simp only [one_mul] at this
        rw [← hz] at this
        exact this
      apply mem_closure_of_tendsto ht
      apply Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
      intro r hr
      rw [hS]
      show (((r * z.im : ℝ) : ℂ) * Complex.I).re = 0 ∧
        |(((r * z.im : ℝ) : ℂ) * Complex.I).im| < 1
      refine ⟨?_, ?_⟩
      · rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]
      · rw [Complex.im_ofReal_mul, Complex.I_im, mul_one, abs_mul, abs_of_pos hr.1]
        have := mul_le_mul_of_nonneg_left h2 hr.1.le
        linarith [hr.2]
  have hT : ∀ z ∈ closure OMA.S_mo_374265.S, z.re = 0 ∧ |z.im| ≤ 1 := by
    intro z hz
    rw [hcl] at hz
    exact hz
  have hF : Differentiable ℂ OMA.S_mo_374265.F := by
    show Differentiable ℂ (fun z : ℂ => z ^ 2)
    exact differentiable_id.pow 2
  refine ⟨isOpen_univ, hF, hS, hcl, ?_, Set.subset_univ _, ?_, hu0, ?_, ?_⟩
  · apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
    apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset
    intro z hz
    obtain ⟨h1, h2⟩ := hT z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have := Complex.norm_le_abs_re_add_abs_im z
    rw [h1, abs_zero, zero_add] at this
    linarith
  · rw [hS]
    refine ⟨Complex.zero_re, ?_⟩
    rw [Complex.zero_im, abs_zero]
    norm_num
  · intro z hz
    obtain ⟨h1, -⟩ := hT z hz
    rw [hu0, hu, h1]
    nlinarith [sq_nonneg z.im]
  · refine ⟨⟨0, 1 / 2⟩, ?_, ?_⟩
    · rw [hS]
      show (0 : ℝ) = 0 ∧ |(1 / 2 : ℝ)| < 1
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
    · rw [hu0, hu]
      show (0 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 ≠ 0
      norm_num
