import OMAStatements.S_mo_162046
import Mathlib

/-!
Separate the two one-variable powers. The mixed derivative vanishes and each squared first derivative times the second derivative has the same magnitude.
-/

open OMA.S_mo_162046 in
theorem OMA.solution : type_of% @OMA.S_mo_162046.main := by
  intro x y hx hy
  let f : ℝ → ℝ := fun t => t ^ ((4 : ℝ) / 3)
  have dx (a b : ℝ) : ux a b = deriv f a := by
    change deriv (fun t => f t - f b) a = _
    rw [deriv_sub_const]
  have dy (a b : ℝ) : uy a b = -deriv f b := by
    change deriv (fun t => f a - f t) b = _
    rw [deriv_const_sub]
  have dxx : uxx x y = deriv (deriv f) x := by simp only [uxx, dx]
  have dxy : uxy x y = 0 := by simp [uxy, dx]
  have dyy : uyy x y = -deriv (deriv f) y := by
    simp only [uyy, dy]
    exact deriv.neg
  have h (t : ℝ) (ht : 0 < t) : (deriv f t) ^ 2 * deriv (deriv f) t = 64 / 81 := by
    unfold f
    rw [Real.deriv_rpow_const', deriv_const_mul_field, Real.deriv_rpow_const]
    have e : (t ^ ((4 : ℝ) / 3 - 1)) ^ 2 * t ^ ((4 : ℝ) / 3 - 1 - 1) = 1 := by
      rw [sq, ← Real.rpow_add ht, ← Real.rpow_add ht]
      norm_num
    linear_combination (64 / 81) * e
  rw [dxx, dxy, dyy, dx, dy, neg_sq, mul_zero, mul_neg, h x hx, h y hy]
  ring
