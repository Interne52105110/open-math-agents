import OMAStatements.S_mo_410147
import Mathlib

/-!
Write `w = L / μ`. Then `p μ + q L = μ (p + q w)`, so the peripheral length is `‖μ‖ ‖p + q w‖`
and `‖p + q w‖ ^ 2 = (p + q w.re) ^ 2 + (q w.im) ^ 2`. Part (A) follows from `|z.re| ≤ ‖z‖`,
`1 ≤ ‖μ‖` and the triangle inequality; part (B) is algebra on the explicit quadratic form.
-/

theorem OMA.solution : type_of% @OMA.S_mo_410147.main := by
  intro K σ vol inj μ L E c₁ c₂ hA hμ hσ h6
  have hkey : ∀ k (p q : ℝ), (p : ℂ) * μ k + (q : ℂ) * L k
      = μ k * ((p : ℂ) + (q : ℂ) * (L k / μ k)) := by
    intro k p q
    have hm : μ k ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le one_pos (hμ k)).ne'
    linear_combination (-(q : ℂ) * L k) * (mul_inv_cancel₀ hm)
  have hre : ∀ (p q : ℝ) (w : ℂ), ((p : ℂ) + (q : ℂ) * w).re = p + q * w.re := by
    intro p q w
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hz : ∀ (p q : ℝ) (w : ℂ),
      ‖(p : ℂ) + (q : ℂ) * w‖ ^ 2 = (p + q * w.re) ^ 2 + (q * w.im) ^ 2 := by
    intro p q w
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im]
    ring
  have hform : ∀ k (p q : ℝ), OMA.S_mo_410147.surgeryForm (μ k) (L k) p q
      = (‖μ k‖ ^ 2 / OMA.S_mo_410147.cuspArea (μ k) (L k))
        * ((p + q * (L k / μ k).re) ^ 2 + (q * (L k / μ k).im) ^ 2) := by
    intro k p q
    rw [OMA.S_mo_410147.surgeryForm, OMA.S_mo_410147.peripheralLength, hkey, norm_mul,
      mul_pow, hz]
    ring
  have h10 : ∀ k, OMA.S_mo_410147.surgeryForm (μ k) (L k) 1 0
      = ‖μ k‖ ^ 2 / OMA.S_mo_410147.cuspArea (μ k) (L k) := by
    intro k
    rw [hform]
    ring
  refine ⟨?_, ?_⟩
  · intro k p q hg hE
    have h := h6 k p q hg hE
    rw [OMA.S_mo_410147.peripheralLength, hkey, norm_mul] at h
    have h1 : |(p : ℝ) + (q : ℝ) * (L k / μ k).re| ≤ 6 := by
      rw [← hre]
      calc _ ≤ ‖((p : ℝ) : ℂ) + ((q : ℝ) : ℂ) * (L k / μ k)‖ := Complex.abs_re_le_norm _
        _ ≤ ‖μ k‖ * ‖((p : ℝ) : ℂ) + ((q : ℝ) : ℂ) * (L k / μ k)‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (hμ k)
        _ ≤ 6 := h
    refine ⟨h1, ?_⟩
    intro hq
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have hsplit : (p : ℝ) / q + 2 * (σ k : ℝ)
        = ((p : ℝ) + q * (L k / μ k).re) / q + (2 * (σ k : ℝ) - (L k / μ k).re) := by
      linear_combination (-(L k / μ k).re) * (mul_inv_cancel₀ hq')
    calc |(p : ℝ) / q + 2 * (σ k : ℝ)|
        = |((p : ℝ) + q * (L k / μ k).re) / q + (2 * (σ k : ℝ) - (L k / μ k).re)| := by
          rw [hsplit]
      _ ≤ |((p : ℝ) + q * (L k / μ k).re) / q| + |2 * (σ k : ℝ) - (L k / μ k).re| :=
          abs_add_le _ _
      _ = |(p : ℝ) + q * (L k / μ k).re| / |(q : ℝ)| + |2 * (σ k : ℝ) - (L k / μ k).re| := by
          rw [abs_div]
      _ ≤ 6 / |(q : ℝ)| + (c₁ * vol k * inj k ^ (-3 : ℤ) + c₂) :=
          add_le_add (by gcongr) (hσ k)
  · intro k
    refine ⟨?_, ?_⟩
    · intro p q
      rw [h10, hform]
    · have hc : 0 < ‖μ k‖ ^ 2 / OMA.S_mo_410147.cuspArea (μ k) (L k) :=
        div_pos (pow_pos (lt_of_lt_of_le one_pos (hμ k)) 2) (hA k)
      rw [hform k 1 1, hform k 1 (-1), h10, eq_div_iff (mul_pos four_pos hc).ne']
      ring
