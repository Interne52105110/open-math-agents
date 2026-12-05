import OMAStatements.S_mo_248557
import Mathlib

/-!
Lower bound: `d(p,q) ≤ d(x,p) + d(x,y) + d(y,q)` and `min a b` is at most `a` and `b`.
Equality: if `a ≤ b` take `x = p, y = q`; otherwise take `x = y = p`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_248557.main := by
  intro X _ p q a b ha hb
  refine ⟨fun x y => ?_, ?_⟩
  · have hm : 0 ≤ min a b := le_min ha hb
    have h4 := dist_triangle4 p x y q
    rw [dist_comm p x] at h4
    have e1 := mul_le_mul_of_nonneg_left h4 hm
    have e2 := mul_le_mul_of_nonneg_right (min_le_left a b) (dist_nonneg (x := x) (y := y))
    have e3 := mul_le_mul_of_nonneg_right (min_le_right a b)
      (add_nonneg (dist_nonneg (x := x) (y := p)) (dist_nonneg (x := y) (y := q)))
    linarith
  · by_cases hab : a ≤ b
    · exact ⟨p, q, by simp [min_eq_left hab]⟩
    · exact ⟨p, p, by simp [min_eq_right (not_le.1 hab).le]⟩
