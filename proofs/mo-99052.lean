import OMAStatements.S_mo_99052
import Mathlib

/-!
Forward: z = -(x+y), and the identity is a polynomial identity.
Backward: take square roots x, y of X, Y. Then (X+Y-Z)^2 - (2xy)^2 = 0, so X+Y-Z = 2xy or -2xy.
In the second case take z = -(x+y); in the first replace y by -y and take z = -(x-y).
-/

theorem OMA.solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x, y, z, h, rfl, rfl, rfl⟩
    have hz : z = -(x+y) := by linear_combination h
    subst hz
    ring
  · intro h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq X (by norm_num : 0 < 2)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq Y (by norm_num : 0 < 2)
    have h2 : (X+Y-Z - 2*x*y) * (X+Y-Z + 2*x*y) = 0 := by
      linear_combination h - 4*y^2*hx - 4*X*hy
    rcases mul_eq_zero.mp h2 with h3 | h3
    · refine ⟨x, -y, -(x-y), by ring, hx, by linear_combination hy, ?_⟩
      linear_combination hx + hy + h3
    · refine ⟨x, y, -(x+y), by ring, hx, hy, ?_⟩
      linear_combination hx + hy + h3
