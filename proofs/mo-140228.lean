import OMAStatements.S_mo_140228
import Mathlib

/-!
Take `g x = (δ/2) / (1 + x)`. It is within `δ/2` of the zero function on `[0, 1]`, it is interpolated
by `a = δ/2, b = 1`, and any interpolant through two distinct sites must have `a = (δ/2) b` and then
`b = 1`. The second conjunct is `0 / _ = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_140228.main := by
  refine ⟨fun δ hδ => ⟨fun x => OMA.S_mo_140228.rat (δ/2) 1 x, ?_, ?_⟩, ?_⟩
  · intro x hx
    show |(δ/2) / (1 + 1*x) - 0 / (1 + 0*x)| < δ
    have h1 : (1:ℝ) ≤ 1 + 1 * x := by linarith [hx.1]
    have h2 : (δ/2) / (1 + 1*x) ≤ δ/2 := div_le_self (by linarith) h1
    have h3 : 0 ≤ (δ/2) / (1 + 1*x) := div_nonneg (by linarith) (by linarith)
    rw [zero_div, sub_zero, abs_of_nonneg h3]
    linarith
  · intro u hu v hv huv
    refine ⟨⟨δ/2, 1, fun x hx => ne_of_gt (by linarith [hx.1]), rfl, rfl⟩,
      fun a b hbu hbv e1 e2 => ?_⟩
    have hu' : (1:ℝ) + 1*u ≠ 0 := ne_of_gt (by linarith [hu.1])
    have hv' : (1:ℝ) + 1*v ≠ 0 := ne_of_gt (by linarith [hv.1])
    change a / (1 + b*u) = (δ/2) / (1 + 1*u) at e1
    change a / (1 + b*v) = (δ/2) / (1 + 1*v) at e2
    rw [div_eq_div_iff hbu hu'] at e1
    rw [div_eq_div_iff hbv hv'] at e2
    have ha : a * (u - v) = (δ/2 * b) * (u - v) := by linear_combination e1 - e2
    have ha' : a = δ/2 * b := mul_right_cancel₀ (sub_ne_zero.mpr huv) ha
    have hb : (δ/2) * (b - 1) = 0 := by linear_combination e1 - (1 + u) * ha'
    have hb1 : b - 1 = 0 := (mul_eq_zero.mp hb).resolve_left (ne_of_gt (by linarith))
    rw [sub_zero, show b = 1 by linarith, abs_one]
  · intro x hx
    refine ⟨?_, ne_of_gt (by linarith [hx.1])⟩
    show 0 / (1 + 0*x) = 0 / (1 + 1*x)
    simp only [zero_div]
