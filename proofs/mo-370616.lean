import OMAStatements.S_mo_370616
import Mathlib

/-!
Polarize the diagonal identity and rewrite the cyclic sum using skew symmetry.
-/

theorem OMA.solution : type_of% @OMA.S_mo_370616.main := by
  intro k L _ _ _
  constructor
  · intro f h x y
    rw [h, neg_zero]
  intro ω h hc x y z
  have skew (a b : L) : ω a b + ω b a = 0 := by
    simpa [map_add, h] using h (b + a)
  have e := hc x y z
  rw [← lie_skew z x, map_neg, LinearMap.neg_apply] at e
  linear_combination -e + skew ⁅y, z⁆ x - skew ⁅x, z⁆ y
