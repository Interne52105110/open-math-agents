import OMAStatements.S_mo_138630
import Mathlib

/-!
Since 0 < u < 1, both u and 1 - u are nonzero; put each side over the common denominator
u * (1 - u) and compare numerators with ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_138630.main := by
  intro u p x hu0 hu1
  have hu : u ≠ 0 := ne_of_gt hu0
  have h1u : 1 - u ≠ 0 := ne_of_gt (sub_pos.2 hu1)
  have hd : u * (1 - u) ≠ 0 := mul_ne_zero hu h1u
  constructor
  · rw [div_add_div _ _ hu h1u, div_eq_div_iff hd hd]
    ring
  · rw [div_sub_div _ _ hu h1u, div_eq_div_iff hd hd]
    ring
