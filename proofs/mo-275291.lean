import OMAStatements.S_mo_275291
import Mathlib

/-!
Since `B t (T t u) = u`, for `y = T t₀ u` we get `B t y - B t₀ y = B t (T t₀ u - T t u)`.
Strong continuity: with `‖B t‖ ≤ M` near `t₀` (also at `t₀`), approximate a general `y` by an element
`T t₀ u` of the dense range and use a three-term estimate. Norm continuity: the relative smallness of
`T t u - T t₀ u` bounds `‖(B t - B t₀) y‖ ≤ M ε' ‖y‖` on the dense range, hence everywhere (closed
condition), and `opNorm_le_bound` concludes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_275291.main := by
  intro X H _ _ _ t₀ A B hB D hD T hdense hM
  obtain ⟨M, hM0, hMev⟩ := hM
  have hBT : ∀ t (u : D), B t (T t u) = u := fun t u => hB t ⟨(u : H), hD t u.property⟩
  have hkey : ∀ t (u : D), B t (T t₀ u) - B t₀ (T t₀ u) = B t (T t₀ u - T t u) := by
    intro t u
    rw [map_sub, hBT t u, hBT t₀ u]
  have hM₀ : ‖B t₀‖ ≤ M := hMev.self_of_nhds
  refine ⟨fun hcont y => ?_, fun hsmall => ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hpos : 0 < 3 * M + 3 := by linarith
    obtain ⟨δ, hδ0, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ 3 * (M * δ) < ε := by
      refine ⟨ε / (3 * M + 3), div_pos hε hpos, ?_⟩
      have h1 : ε / (3 * M + 3) * (3 * M + 3) = ε := by
        linear_combination ε * inv_mul_cancel₀ hpos.ne'
      nlinarith [div_pos hε hpos]
    obtain ⟨u, hu⟩ := hdense.exists_dist_lt y hδ0
    have hu' : ‖y - T t₀ u‖ < δ := by
      rw [← dist_eq_norm]
      exact hu
    filter_upwards [hMev, Metric.tendsto_nhds.1 (hcont u).tendsto δ hδ0] with t ht1 ht2
    have ht2' : ‖T t₀ u - T t u‖ < δ := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact ht2
    show dist (B t y) (B t₀ y) < ε
    rw [dist_eq_norm]
    have e1 : B t y - B t₀ y =
        B t (y - T t₀ u) + B t (T t₀ u - T t u) - B t₀ (y - T t₀ u) := by
      rw [← hkey]
      simp only [map_sub]
      abel
    rw [e1]
    have b1 : ‖B t (y - T t₀ u)‖ ≤ M * δ :=
      ((B t).le_opNorm _).trans (mul_le_mul ht1 hu'.le (norm_nonneg _) hM0.le)
    have b2 : ‖B t (T t₀ u - T t u)‖ ≤ M * δ :=
      ((B t).le_opNorm _).trans (mul_le_mul ht1 ht2'.le (norm_nonneg _) hM0.le)
    have b3 : ‖B t₀ (y - T t₀ u)‖ ≤ M * δ :=
      ((B t₀).le_opNorm _).trans (mul_le_mul hM₀ hu'.le (norm_nonneg _) hM0.le)
    have n1 := norm_sub_le (B t (y - T t₀ u) + B t (T t₀ u - T t u)) (B t₀ (y - T t₀ u))
    have n2 := norm_add_le (B t (y - T t₀ u)) (B t (T t₀ u - T t u))
    linarith
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hε' : 0 < ε / 2 / M := div_pos (half_pos hε) hM0
    have hMe : M * (ε / 2 / M) = ε / 2 := by
      linear_combination (ε / 2) * mul_inv_cancel₀ hM0.ne'
    filter_upwards [hMev, hsmall _ hε'] with t ht1 ht2
    have hS : ∀ y : H, ‖(B t - B t₀) y‖ ≤ M * (ε / 2 / M) * ‖y‖ := by
      intro y
      refine hdense.induction_on y
        (isClosed_le ((B t - B t₀).continuous.norm) (continuous_const.mul continuous_norm)) ?_
      intro u
      show ‖B t (T t₀ u) - B t₀ (T t₀ u)‖ ≤ M * (ε / 2 / M) * ‖T t₀ u‖
      rw [hkey]
      calc ‖B t (T t₀ u - T t u)‖ ≤ ‖B t‖ * ‖T t₀ u - T t u‖ := (B t).le_opNorm _
        _ ≤ M * (ε / 2 / M * ‖T t₀ u‖) := by
          rw [norm_sub_rev]
          exact mul_le_mul ht1 (ht2 u) (norm_nonneg _) hM0.le
        _ = M * (ε / 2 / M) * ‖T t₀ u‖ := by ring
    have hb := (B t - B t₀).opNorm_le_bound (by rw [hMe]; linarith) hS
    show dist (B t) (B t₀) < ε
    rw [dist_eq_norm]
    linarith
