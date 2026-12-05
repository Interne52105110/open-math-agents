import OMAStatements.S_mo_382553
import Mathlib

/-!
The centre 0 lies in the ball. The points r and -r are distinct points of the circle of
radius r, and every point of that circle is at distance exactly r from 0, so both are
nearest points.
-/

theorem OMA.solution : type_of% @OMA.S_mo_382553.main := by
  intro r hr
  have key : ∀ u ∈ Metric.sphere (0 : ℂ) r, dist (0 : ℂ) u = r := fun u hu => by
    rw [dist_comm]
    exact hu
  have hz : (r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hw : -(r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by
    rw [mem_sphere_zero_iff_norm, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  refine ⟨Metric.mem_ball_self hr, (r : ℂ), -(r : ℂ), ?_, hz, hw, ?_, ?_⟩
  · intro h
    have h2 : (r : ℂ) = 0 := by linear_combination h / 2
    exact hr.ne' (Complex.ofReal_eq_zero.1 h2)
  · intro u hu
    exact ((key _ hz).trans (key u hu).symm).le
  · intro u hu
    exact ((key _ hw).trans (key u hu).symm).le
