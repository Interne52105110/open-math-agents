import OMAStatements.S_mo_330432
import Mathlib

/-!
The statement is false. Take `a = 1`, `f = g = id`, `P r y z = y - 1`, `Q = 0`: for `r > 0` both sides of
the equilibrium hypothesis say `r = 1`. The functions `x t = exp (-t)`, `y t = exp t + 1`, `z = 1`,
`u = 1` are positive, start with `x 0 = u 0 = 1` and solve the four equations
(`x' = -exp (-t) = 1 - (exp t + 1) * exp (-t)`, `y' = exp t = y - 1`, `z' = 0`, `u' = 0 = 1 - 1 * 1`).
Then `u` tends to `1`, while `x` tends to `0`, not to `1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330432.main) := by
  intro h
  have hA : ∀ r > (0 : ℝ), 0 < r ∧ 0 < r ∧ 0 < deriv (fun r : ℝ => r) r := by
    intro r hr
    refine ⟨hr, hr, ?_⟩
    simp
  have hB : StrictMonoOn (fun r : ℝ => r) (Set.Ioi 0) := fun _ _ _ _ hab => hab
  have hC : ∀ r > (0 : ℝ), ((1 : ℝ) - r * r = 0 ↔
      ∃ y > (0 : ℝ), ∃ z > (0 : ℝ), (1 : ℝ) - y * r = 0 ∧ y - 1 = 0 ∧ (0 : ℝ) = 0) := by
    intro r hr
    constructor
    · intro h0
      have hr1 : r = 1 := by nlinarith
      exact ⟨1, one_pos, 1, one_pos, by rw [hr1]; ring, by ring, rfl⟩
    · rintro ⟨y, -, _, -, h1, h2, -⟩
      have hy1 : y = 1 := by linarith
      rw [hy1] at h1
      have hr1 : r = 1 := by linarith
      rw [hr1]
      ring
  have hD : ∀ t ≥ (0 : ℝ), 0 < Real.exp (-t) ∧ 0 < Real.exp t + 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      HasDerivAt (fun t : ℝ => Real.exp (-t)) (1 - (Real.exp t + 1) * Real.exp (-t)) t ∧
      HasDerivAt (fun t : ℝ => Real.exp t + 1) (Real.exp t + 1 - 1) t ∧
      HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t ∧
      HasDerivAt (fun _ : ℝ => (1 : ℝ)) (1 - 1 * 1) t := by
    intro t _
    refine ⟨Real.exp_pos _, by positivity, one_pos, one_pos, ?_, ?_, hasDerivAt_const t 1, ?_⟩
    · have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_id' t).neg.exp
      have e : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      convert h1 using 1
      linear_combination (-1 : ℝ) * e
    · have h2 : HasDerivAt (fun t : ℝ => Real.exp t + 1) (Real.exp t) t :=
        (Real.hasDerivAt_exp t).add_const 1
      convert h2 using 1
      ring
    · rw [show (1 : ℝ) - 1 * 1 = 0 by norm_num]
      exact hasDerivAt_const t 1
  have h1 := h 1 (fun r => r) (fun r => r) (fun _ y _ => y - 1) (fun _ _ _ => 0) one_pos hA hB hC
    (fun t => Real.exp (-t)) (fun t => Real.exp t + 1) (fun _ => 1) (fun _ => 1) (by simp) hD 1
    tendsto_const_nhds
  have h2 : Filter.Tendsto (fun t : ℝ => Real.exp (-t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  exact one_ne_zero (tendsto_nhds_unique h1 h2)
