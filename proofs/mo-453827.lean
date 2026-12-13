import OMAStatements.S_mo_453827
import Mathlib

/-!
Inside the open interval the cutoff agrees locally with the exponential.
Differentiate the quotient and apply the chain rule.
-/

open OMA.S_mo_453827 in
theorem OMA.solution : type_of% @OMA.S_mo_453827.main := by
  intro x hx
  have hn : 1 - x ^ 2 ≠ 0 := by
    have h := abs_lt.mp hx
    nlinarith
  have hd := ((hasDerivAt_const x (-1 : ℝ)).div
    ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).pow 2)) hn).exp
  have he : mollifier =ᶠ[nhds x] (fun y : ℝ => Real.exp (-1 / (1 - y ^ 2))) := by
    filter_upwards [isOpen_lt continuous_abs (continuous_const (y := (1 : ℝ))) |>.mem_nhds hx]
      with y hy
    exact if_pos hy
  have hval : (-2*x) / (1-x^2)^2 * mollifier x =
      Real.exp (-1 / (1 - x ^ 2)) *
        ((0 * (1 - x ^ 2) - (-1) * (0 - (2 : ℕ) * x ^ (2 - 1 : ℕ) * 1)) /
          (1 - x ^ 2) ^ 2) := by
    rw [he.eq_of_nhds]
    norm_num
    ring
  rw [hval]
  exact hd.congr_of_eventuallyEq he
