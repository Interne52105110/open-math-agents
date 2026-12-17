import OMAStatements.S_mo_128668
import Mathlib

/-!
Weight the two inequalities by a and b. Conversely take k equal to da and j equal to y.
The coordinate identities follow by multiplying the Bezout relation.
-/

open OMA.S_mo_128668 in
theorem OMA.solution : type_of% @OMA.S_mo_128668.main := by
  intro a b d p q ha hb hd h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · rintro ⟨k, hk, j, hx, hy⟩
      apply nonneg_of_mul_nonneg_right _ hk
      convert add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy) using 1
      ring
    · intro hxy
      refine ⟨d*a, by positivity, y, ?_, ?_⟩
      · have g := mul_nonneg hd.le hxy
        rw [mul_add, ← mul_assoc, ← mul_assoc d b] at g
        exact g
      · simp
  · intro x y
    constructor
    · linear_combination x * h
    · linear_combination y * h
  · intro u v
    constructor
    · linear_combination u * h
    · linear_combination v * h
  · ring
  · linear_combination d * h
