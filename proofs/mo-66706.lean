import OMAStatements.S_mo_66706
import Mathlib

/-!
Disproof with `u(x, y) = exp(-x)`: `u_xx + u_yy + u_x = exp(-x) + 0 - exp(-x) = 0`, so `u` is
`ℒ`-harmonic, but the rotated function is `(x, y) ↦ exp(y)`, whose drifted Laplacian at the
origin equals `exp 0 = 1 ≠ 0`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_66706.main) := by
  intro h
  have hd1 : ∀ t : ℝ, deriv (fun s : ℝ => Real.exp (-s)) t = -Real.exp (-t) := fun t =>
    ((hasDerivAt_neg' (x := t)).exp.congr_deriv (by ring)).deriv
  have hd3 : ∀ t : ℝ, deriv (fun s : ℝ => -Real.exp (-s)) t = Real.exp (-t) := fun t =>
    ((hasDerivAt_neg' (x := t)).exp.neg.congr_deriv (by ring)).deriv
  have hd2 : ∀ t : ℝ, deriv (fun s : ℝ => Real.exp s) t = Real.exp t := fun t =>
    (Real.hasDerivAt_exp t).deriv
  have e1 : (fun x' : ℝ => deriv (fun x'' : ℝ => Real.exp (-x'')) x') =
      fun x' : ℝ => -Real.exp (-x') := funext hd1
  have hu : OMA.S_mo_66706.IsLHarmonicOnDisc (fun x (_ : ℝ) => Real.exp (-x)) := by
    intro x y _
    show deriv (fun x' => deriv (fun x'' => Real.exp (-x'')) x') x +
      deriv (fun y' => deriv (fun _ : ℝ => Real.exp (-x)) y') y +
      deriv (fun x' => Real.exp (-x')) x = 0
    rw [e1, hd3, hd1]
    simp only [deriv_const]
    ring
  have h0 := h _ hu 0 0 (by norm_num)
  have e : OMA.S_mo_66706.driftedLaplacian
      (OMA.S_mo_66706.rot90 (fun x (_ : ℝ) => Real.exp (-x))) 0 0 = 1 := by
    show deriv (fun x' => deriv (fun _ : ℝ => Real.exp (-(-(0 : ℝ)))) x') 0 +
      deriv (fun y' => deriv (fun y'' : ℝ => Real.exp (-(-y''))) y') 0 +
      deriv (fun _ : ℝ => Real.exp (-(-(0 : ℝ)))) 0 = 1
    simp only [neg_neg, deriv_const, hd2, Real.exp_zero, zero_add, add_zero]
  rw [e] at h0
  exact one_ne_zero h0
