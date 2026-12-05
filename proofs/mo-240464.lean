import OMAStatements.S_mo_240464
import Mathlib

/-!
If both determinants vanished, then `a * (e*h - f*g)` and `c * (e*h - f*g)` would be linear
combinations of them, hence zero; as `e*h - f*g ≠ 0` this forces `a = c = 0`, so `a*d - b*c = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h h1 h2
  by_contra hc
  obtain ⟨hx, hy⟩ := not_or.1 hc
  have hx' : a * g - c * e = 0 := of_not_not hx
  have hy' : a * h - c * f = 0 := of_not_not hy
  have ha : a * (e * h - f * g) = 0 := by linear_combination e * hy' - f * hx'
  have hc2 : c * (e * h - f * g) = 0 := by linear_combination g * hy' - h * hx'
  have ha0 : a = 0 := (mul_eq_zero.1 ha).resolve_right h2
  have hc0 : c = 0 := (mul_eq_zero.1 hc2).resolve_right h2
  exact h1 (by rw [ha0, hc0]; ring)
