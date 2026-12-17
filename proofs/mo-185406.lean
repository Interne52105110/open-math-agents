import OMAStatements.S_mo_185406
import Mathlib

/-!
Integrate by parts twice at an odd frequency. The scaled coefficients
of a twice continuously differentiable function stay bounded, whereas
the proposed values grow linearly after scaling.
-/

open OMA.S_mo_185406 Real in
theorem OMA.solution : type_of% @OMA.S_mo_185406.main := by
  rintro ⟨g,hg,h⟩
  have gd : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have gc := gd.continuous_deriv_one
  obtain ⟨C,hC⟩ := (show IsCompact (Set.uIcc (0 : ℝ) π) from isCompact_uIcc).exists_bound_of_continuousOn gc.continuousOn
  obtain ⟨k,hk⟩ := exists_nat_gt (C * π + deriv g π + deriv g 0)
  let n := 2*k+1
  have hn : (-1 : ℝ)^n = -1 := by simp [n,pow_add,pow_mul]
  have aux (f p q : ℝ → ℝ) (hp : ∀ x, HasDerivAt f (p x) x)
      (hq : ∀ x, HasDerivAt p (q x) x) (cq : Continuous q) :
      coeff f n * n * n = -p π - p 0 - coeff q n := by
    have cp : Continuous p := continuous_iff_continuousAt.mpr fun x => (hq x).continuousAt
    have ds (x : ℝ) : HasDerivAt (fun y : ℝ => sin (n*y)) (cos (n*x)*n) x :=
      by simpa using ((hasDerivAt_id' x).const_mul (n : ℝ)).sin
    have dc (x : ℝ) : HasDerivAt (fun y : ℝ => cos (n*y)) (sin (n*x)* -(n : ℝ)) x := by
      simpa using ((hasDerivAt_id' x).const_mul (n : ℝ)).cos
    have a := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := π) (u' := p) (v' := fun x => cos (n*x)*n)
      (fun x _ => hp x) (fun x _ => ds x) (cp.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have b := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := π) (u' := q) (v' := fun x => sin (n*x)* -(n : ℝ))
      (fun x _ => hq x) (fun x _ => dc x) (cq.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    simp only [← mul_assoc, intervalIntegral.integral_mul_const, sin_nat_mul_pi,
      mul_zero, sin_zero, sub_zero, zero_sub] at a
    simp only [← mul_assoc, intervalIntegral.integral_mul_const, cos_nat_mul_pi,
      hn, mul_zero, cos_zero, mul_one] at b
    rw [mul_neg, mul_neg, mul_one] at b
    unfold coeff
    rw [a, neg_mul]
    exact b
  have a := aux g (deriv g) (deriv (deriv g))
    (fun x => (hg.differentiable (by norm_num) x).hasDerivAt)
    (fun x => (hg.differentiable_deriv_two x).hasDerivAt) gc
  have b := aux (fun x => x) (fun _ => 1) (fun _ => 0) hasDerivAt_id'
    (fun x => hasDerivAt_const x 1) continuous_const
  have z : coeff (fun _ => 0) n = 0 := by simp [coeff]
  rw [z] at b
  rw [h n (by unfold n; omega), mul_assoc (n : ℝ), mul_assoc (n : ℝ), b] at a
  have bound : ‖coeff (deriv (deriv g)) n‖ ≤ C * |π - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)).trans
      (hC x (Set.uIoc_subset_uIcc hx))
  rw [sub_zero, abs_of_pos pi_pos, Real.norm_eq_abs] at bound
  have hn' : (n : ℝ) = 2*k+1 := by simp [n]
  linarith [(abs_le.mp bound).2, Nat.cast_nonneg (α := ℝ) k]

