import OMAStatements.S_mo_226510
import Mathlib

/-!
Take the doubly covered great circle `F = (cos 2t, sin 2t, 0)`, of constant squared speed
`g = 4`, satisfying `F'' + 4 F = 0`. The function `u = cos` is `2π`-periodic and
`-u'' / 4 = (1/4) u`, an eigenvalue `1/4 ∈ (0, 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_226510.main := by
  have dcp : ∀ t : ℝ, deriv (fun t => Real.cos (2 * t)) t = -(2 * Real.sin (2 * t)) := fun t =>
    (((hasDerivAt_id' t).const_mul (2 : ℝ)).cos.congr_deriv (by ring)).deriv
  have dsp : ∀ t : ℝ, deriv (fun t => Real.sin (2 * t)) t = 2 * Real.cos (2 * t) := fun t =>
    (((hasDerivAt_id' t).const_mul (2 : ℝ)).sin.congr_deriv (by ring)).deriv
  have dc : deriv (fun t => Real.cos (2 * t)) = fun t => -(2 * Real.sin (2 * t)) := funext dcp
  have ds : deriv (fun t => Real.sin (2 * t)) = fun t => 2 * Real.cos (2 * t) := funext dsp
  have dc2p : ∀ t : ℝ, deriv (fun t => -(2 * Real.sin (2 * t))) t = -(4 * Real.cos (2 * t)) :=
    fun t => ((((hasDerivAt_id' t).const_mul (2 : ℝ)).sin.const_mul (2 : ℝ)).neg.congr_deriv
      (by ring)).deriv
  have ds2p : ∀ t : ℝ, deriv (fun t => 2 * Real.cos (2 * t)) t = -(4 * Real.sin (2 * t)) :=
    fun t => ((((hasDerivAt_id' t).const_mul (2 : ℝ)).cos.const_mul (2 : ℝ)).congr_deriv
      (by ring)).deriv
  have pc : Function.Periodic (fun t => Real.cos (2 * t)) (2 * Real.pi) := by
    intro t
    show Real.cos (2 * (t + 2 * Real.pi)) = Real.cos (2 * t)
    rw [show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  have ps : Function.Periodic (fun t => Real.sin (2 * t)) (2 * Real.pi) := by
    intro t
    show Real.sin (2 * (t + 2 * Real.pi)) = Real.sin (2 * t)
    rw [show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  have cc : ContDiff ℝ ⊤ (fun t : ℝ => Real.cos (2 * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have cs : ContDiff ℝ ⊤ (fun t : ℝ => Real.sin (2 * t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  refine ⟨![fun t => Real.cos (2 * t), fun t => Real.sin (2 * t), fun _ => 0], 4, Real.cos,
    1 / 4, by norm_num, ?_, ?_, ?_, ?_, Real.cos_periodic, Real.contDiff_cos, ⟨0, by simp⟩,
    by norm_num, by norm_num, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨pc, cc⟩
    · exact ⟨ps, cs⟩
    · exact ⟨fun _ => rfl, contDiff_const⟩
  · intro t
    rw [Fin.sum_univ_three]
    show Real.cos (2 * t) ^ 2 + Real.sin (2 * t) ^ 2 + (0 : ℝ) ^ 2 = 1
    linear_combination Real.cos_sq_add_sin_sq (2 * t)
  · intro t
    rw [Fin.sum_univ_three]
    show deriv (fun t => Real.cos (2 * t)) t ^ 2 + deriv (fun t => Real.sin (2 * t)) t ^ 2 +
      deriv (fun _ : ℝ => (0 : ℝ)) t ^ 2 = 4
    rw [dcp, dsp, deriv_const]
    linear_combination 4 * Real.sin_sq_add_cos_sq (2 * t)
  · intro i t
    fin_cases i
    · show deriv (deriv (fun t => Real.cos (2 * t))) t + 4 * Real.cos (2 * t) = 0
      rw [dc, dc2p]
      ring
    · show deriv (deriv (fun t => Real.sin (2 * t))) t + 4 * Real.sin (2 * t) = 0
      rw [ds, ds2p]
      ring
    · show deriv (deriv (fun _ : ℝ => (0 : ℝ))) t + 4 * 0 = 0
      simp
  · intro t
    show -(deriv (deriv Real.cos) t) / 4 = 1 / 4 * Real.cos t
    have hn : deriv (fun x => -Real.sin x) t = -Real.cos t := (Real.hasDerivAt_sin t).neg.deriv
    rw [Real.deriv_cos', hn]
    ring
