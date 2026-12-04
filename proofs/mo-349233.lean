import OMAStatements.S_mo_349233
import Mathlib

/-!
The field (y, -x) is smooth and 1-Lipschitz. (sin, cos) and (0, 0) are two distinct solutions with
x 0 = 0 and y (pi/2) = 0. For any solution, x t * cos t - y t * sin t has derivative zero, hence is
constant; it is 0 at t = 0 and -y (pi/2) at t = pi/2, so y (pi/2) = 1 is impossible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_349233.main := by
  refine ⟨contDiff_snd.prodMk contDiff_fst.neg, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simp only [Prod.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rw [neg_sub_neg, abs_sub_comm q.1 p.1]
    exact (max_comm _ _).le
  · refine ⟨Real.sin, Real.cos, fun _ => 0, fun _ => 0, fun t => ⟨Real.hasDerivAt_sin t,
      Real.hasDerivAt_cos t⟩, fun t => ⟨hasDerivAt_const t (0 : ℝ),
      (hasDerivAt_const t (0 : ℝ)).congr_deriv neg_zero.symm⟩, Real.sin_zero,
      Real.cos_pi_div_two, rfl, rfl, fun h => ?_⟩
    have h0 := congrFun h 0
    simp at h0
  · rintro ⟨x, y, hxy, hx0, hy1⟩
    have hu : ∀ t, HasDerivAt (fun t => x t * Real.cos t - y t * Real.sin t) 0 t := fun t =>
      (((hxy t).1.mul (Real.hasDerivAt_cos t)).sub ((hxy t).2.mul (Real.hasDerivAt_sin t))).congr_deriv
        (by ring)
    have hc := is_const_of_deriv_eq_zero (fun t => (hu t).differentiableAt) (fun t => (hu t).deriv)
      0 (Real.pi / 2)
    simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, hx0, hy1]
      at hc
    norm_num at hc
