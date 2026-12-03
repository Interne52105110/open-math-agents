import OMAStatements.S_arxiv_1804_09945
import Mathlib

/-!
With s = μ + ‖ξ‖², the squared norm of the strain map is s ^ ((p - 2) / 2) * ‖ξ‖².
At μ = 0 this is ‖ξ‖ ^ p. For μ > 0 write s ^ (p / 2) = s ^ (p / 2 - 1) * s; the three claims
follow from ‖ξ‖² ≤ s, s = ‖ξ‖² + μ, and a case split on μ ≤ ‖ξ‖² with c = 2 + 2 ^ (p / 2).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_09945.main := by
  intro p hp
  have hS : ∀ (n : ℕ) (μ : ℝ), 0 ≤ μ → ∀ ξ : EuclideanSpace ℝ (Fin n × Fin n),
      ‖OMA.S_arxiv_1804_09945.strainMap p μ ξ‖ ^ 2 = (μ + ‖ξ‖ ^ 2) ^ ((p - 2) / 2) * ‖ξ‖ ^ 2 := by
    intro n μ hμ ξ
    have hs : 0 ≤ μ + ‖ξ‖ ^ 2 := by positivity
    unfold OMA.S_arxiv_1804_09945.strainMap
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs _), mul_pow,
      ← Real.rpow_natCast ((μ + ‖ξ‖ ^ 2) ^ ((p - 2) / 4)) 2, ← Real.rpow_mul hs]
    have e : (p - 2) / 4 * ((2 : ℕ) : ℝ) = (p - 2) / 2 := by
      push_cast
      ring
    rw [e]
  refine ⟨?_, 2 + 2 ^ (p / 2), by positivity, ?_⟩
  · intro n ξ
    rw [hS n 0 le_rfl ξ, zero_add]
    by_cases hξ : ξ = 0
    · rw [hξ, norm_zero, Real.zero_rpow (by linarith : p ≠ 0)]
      simp
    · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
      congr 1
      push_cast
      ring
  · intro n μ hμ ξ
    have hs : 0 < μ + ‖ξ‖ ^ 2 := by positivity
    rw [hS n μ hμ.le ξ]
    have e1 : (p - 2) / 2 = p / 2 - 1 := by ring
    have e2 : (μ + ‖ξ‖ ^ 2) ^ (p / 2) = (μ + ‖ξ‖ ^ 2) ^ (p / 2 - 1) * (μ + ‖ξ‖ ^ 2) := by
      rw [Real.rpow_sub_one hs.ne', div_mul_cancel₀ _ hs.ne']
    have hA : 0 ≤ (μ + ‖ξ‖ ^ 2) ^ (p / 2 - 1) := Real.rpow_nonneg hs.le _
    have hAx : 0 ≤ (μ + ‖ξ‖ ^ 2) ^ (p / 2 - 1) * ‖ξ‖ ^ 2 := by positivity
    have h2p : 0 ≤ (2 : ℝ) ^ (p / 2) := by positivity
    have hmp : 0 ≤ μ ^ (p / 2) := Real.rpow_nonneg hμ.le _
    have hx2 : 0 ≤ ‖ξ‖ ^ 2 := by positivity
    have h3 : (μ + ‖ξ‖ ^ 2) ^ (p / 2) ≤
        (2 + 2 ^ (p / 2)) * ((μ + ‖ξ‖ ^ 2) ^ (p / 2 - 1) * ‖ξ‖ ^ 2) +
          (2 + 2 ^ (p / 2)) * μ ^ (p / 2) := by
      have k1 := mul_nonneg h2p hAx
      have k2 := mul_nonneg h2p hmp
      rcases le_or_gt μ (‖ξ‖ ^ 2) with h | h
      · have k3 := mul_le_mul_of_nonneg_left (by linarith : μ + ‖ξ‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2) hA
        rw [e2]
        nlinarith
      · have k3 : (μ + ‖ξ‖ ^ 2) ^ (p / 2) ≤ 2 ^ (p / 2) * μ ^ (p / 2) := by
          rw [← Real.mul_rpow (by norm_num) hμ.le]
          exact Real.rpow_le_rpow hs.le (by linarith) (by linarith)
        nlinarith
    rw [e1]
    refine ⟨?_, ?_, h3⟩
    · rw [e2]
      exact mul_le_mul_of_nonneg_left (by linarith) hA
    · rw [e2]
      ring
