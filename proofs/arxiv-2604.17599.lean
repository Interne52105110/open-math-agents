import OMAStatements.S_arxiv_2604_17599
import Mathlib

/-!
With θ the angle between the unit vectors p and q, ‖p - q‖² = 2 - 2 cos θ = (2 sin (θ/2))².
Since p ≠ q, θ > 0, and sin x < x for x > 0 gives ‖p - q‖ = 2 sin (θ/2) < θ.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_17599.main := by
  intro p q hp hq hpq
  set θ := InnerProductGeometry.angle p q with hθ
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg p q
  have hθπ : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi p q
  have hθne : θ ≠ 0 := by
    intro h
    obtain ⟨-, r, hr, hqr⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h
    have hr1 : r = 1 := by
      have := congrArg norm hqr
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hp, hq] at this
      linarith
    exact hpq (by rw [hqr, hr1, one_smul])
  have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθne)
  have hcos : Real.cos θ = inner ℝ p q := by
    rw [hθ, InnerProductGeometry.cos_angle, hp, hq, mul_one, div_one]
  have hsq : ‖p - q‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      rw [← Real.cos_two_mul_eq_one_sub]
      congr 1
      ring
    rw [norm_sub_sq_real, hp, hq, ← hcos, h2]
    ring
  have hs : Real.sin (θ / 2) < θ / 2 := Real.sin_lt (by linarith)
  have hs0 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  rw [dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 hθ0
  rw [hsq]
  nlinarith
