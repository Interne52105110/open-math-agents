import OMAStatements.S_mo_386903
import Mathlib

/-!
By the chain rule the derivative of `p (exp t)` is `p' (exp t) * exp t` and the derivative of
`p (log t)` at a positive point is `p' (log t) / t`, so a multiple zero of the composite
corresponds to a common zero `y = exp x` (positive), respectively `y = log x`, of `p` and `p'`.
For a quadratic `a y ^ 2 + b y + c` the common zeros of the polynomial and of its derivative
`2 a y + b` exist exactly when the discriminant vanishes, and the common zero is then
`-b / (2 a)`.
-/

open Polynomial in
private lemma mo_386903_exp (p : ℝ[X]) :
    (∃ x : ℝ, OMA.S_mo_386903.MultipleZero (fun t => p.eval (Real.exp t)) x) ↔
      ∃ y : ℝ, 0 < y ∧ p.eval y = 0 ∧ p.derivative.eval y = 0 := by
  unfold OMA.S_mo_386903.MultipleZero
  have hd : ∀ x : ℝ, deriv (fun t => p.eval (Real.exp t)) x =
      p.derivative.eval (Real.exp x) * Real.exp x := by
    intro x
    exact ((p.hasDerivAt (Real.exp x)).comp x (Real.hasDerivAt_exp x)).deriv
  constructor
  · rintro ⟨x, h0, h1⟩
    rw [hd x] at h1
    exact ⟨Real.exp x, Real.exp_pos x, h0,
      (mul_eq_zero.1 h1).resolve_right (Real.exp_pos x).ne'⟩
  · rintro ⟨y, hy, h0, h1⟩
    refine ⟨Real.log y, ?_, ?_⟩
    · show p.eval (Real.exp (Real.log y)) = 0
      rw [Real.exp_log hy]
      exact h0
    · rw [hd, Real.exp_log hy, h1, zero_mul]

open Polynomial in
private lemma mo_386903_log (p : ℝ[X]) :
    (∃ x : ℝ, 0 < x ∧ OMA.S_mo_386903.MultipleZero (fun t => p.eval (Real.log t)) x) ↔
      ∃ y : ℝ, p.eval y = 0 ∧ p.derivative.eval y = 0 := by
  unfold OMA.S_mo_386903.MultipleZero
  have hd : ∀ x : ℝ, 0 < x → deriv (fun t => p.eval (Real.log t)) x =
      p.derivative.eval (Real.log x) * x⁻¹ := by
    intro x hx
    exact ((p.hasDerivAt (Real.log x)).comp x (Real.hasDerivAt_log hx.ne')).deriv
  constructor
  · rintro ⟨x, hx, h0, h1⟩
    rw [hd x hx] at h1
    exact ⟨Real.log x, h0, (mul_eq_zero.1 h1).resolve_right (inv_pos.2 hx).ne'⟩
  · rintro ⟨y, h0, h1⟩
    refine ⟨Real.exp y, Real.exp_pos y, ?_, ?_⟩
    · show p.eval (Real.log (Real.exp y)) = 0
      rw [Real.log_exp]
      exact h0
    · rw [hd _ (Real.exp_pos y), Real.log_exp, h1, zero_mul]

private lemma mo_386903_alg (a b c : ℝ) (ha : a ≠ 0) (y : ℝ) :
    (a * y ^ 2 + b * y + c = 0 ∧ 2 * a * y + b = 0) ↔
      (discrim a b c = 0 ∧ y = -b / (2 * a)) := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, eq_div_of_mul_eq (mul_ne_zero two_ne_zero ha) (by linear_combination h1)⟩
    unfold discrim
    linear_combination (b + 2 * a * y) * h1 - 4 * a * h0
  · rintro ⟨hd, hy⟩
    have hd' : b ^ 2 - 4 * a * c = 0 := hd
    have h2 : y * (2 * a) = -b := by
      rw [hy]
      exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero ha)
    have h1 : 2 * a * y + b = 0 := by linear_combination h2
    have h4 : 4 * a * (a * y ^ 2 + b * y + c) = 0 := by
      linear_combination (2 * a * y + b) * h2 - hd'
    exact ⟨(mul_eq_zero.1 h4).resolve_left (mul_ne_zero four_ne_zero ha), h1⟩

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_386903.main := by
  refine ⟨fun p => ⟨mo_386903_exp p, mo_386903_log p⟩, ?_⟩
  intro a b c ha
  have hq0 : ∀ y : ℝ, (C a * X ^ 2 + C b * X + C c : ℝ[X]).eval y =
      a * y ^ 2 + b * y + c := by
    intro y
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have hq1 : ∀ y : ℝ, (derivative (C a * X ^ 2 + C b * X + C c : ℝ[X])).eval y =
      2 * a * y + b := by
    intro y
    simp only [derivative_add, derivative_C_mul, derivative_C, derivative_X_sq, derivative_X,
      eval_add, eval_mul, eval_C, eval_X, eval_one, eval_zero]
    ring
  have hE := mo_386903_exp (C a * X ^ 2 + C b * X + C c)
  have hL := mo_386903_log (C a * X ^ 2 + C b * X + C c)
  simp only [hq0, hq1] at hE hL
  constructor
  · refine hE.trans ?_
    constructor
    · rintro ⟨y, hy, h01⟩
      obtain ⟨hd, hy'⟩ := (mo_386903_alg a b c ha y).1 h01
      refine ⟨hd, ?_⟩
      rw [← hy']
      exact hy
    · rintro ⟨hd, hpos⟩
      exact ⟨-b / (2 * a), hpos, (mo_386903_alg a b c ha _).2 ⟨hd, rfl⟩⟩
  · refine hL.trans ?_
    constructor
    · rintro ⟨y, h01⟩
      exact ((mo_386903_alg a b c ha y).1 h01).1
    · intro hd
      exact ⟨-b / (2 * a), (mo_386903_alg a b c ha _).2 ⟨hd, rfl⟩⟩
