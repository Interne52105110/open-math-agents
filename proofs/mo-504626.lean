import OMAStatements.S_mo_504626
import Mathlib

/-!
Counterexample: `n = 1`, `f x = x 0`, `Z = {0}`, `x = 0`, `δ = 1`. For every small `ε ≠ 0`
the constant vector `ε` lies in the Milnor fiber, but `Z ∩ f⁻¹ {ε}` is empty.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504626.main) := by
  intro h
  obtain ⟨η, hη, H⟩ := h 1 le_rfl (fun x => x 0) {0} 0 (continuous_apply 0)
    isClosed_singleton rfl rfl 1 one_pos
  obtain ⟨r, hr0, hrη, hr1⟩ : ∃ r : ℝ, 0 < r ∧ r < η ∧ r < 1 := by
    refine ⟨min η 1 / 2, ?_, ?_, ?_⟩
    · have := lt_min hη one_pos
      linarith
    · have := min_le_left η 1
      have := lt_min hη one_pos
      linarith
    · have := min_le_right η 1
      have := lt_min hη one_pos
      linarith
  have hnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have key := H (r : ℂ) (by rw [hnorm]; exact hr0) (by rw [hnorm]; exact hrη)
  have hball : (fun _ : Fin 1 => (r : ℂ)) ∈ Metric.ball (0 : Fin 1 → ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖fun _ : Fin 1 => (r : ℂ)‖ ≤ ‖(r : ℂ)‖ := pi_norm_const_le _
      _ < 1 := by rw [hnorm]; exact hr1
  obtain ⟨y, ⟨_, hy0⟩, hy⟩ := key.1 ⟨fun _ => (r : ℂ), hball, rfl⟩
  rw [Set.mem_singleton_iff] at hy0
  rw [Set.mem_preimage, Set.mem_singleton_iff, hy0] at hy
  have h0 : (r : ℂ) = 0 := hy.symm
  rw [Complex.ofReal_eq_zero] at h0
  linarith
