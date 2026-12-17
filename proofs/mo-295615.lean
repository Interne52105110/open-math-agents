import OMAStatements.S_mo_295615
import Mathlib

/-!
Compute the integer invariants. In characteristic three the cube of the difference vanishes.
-/

open OMA.S_mo_295615 in
theorem OMA.solution : type_of% @OMA.S_mo_295615.main := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro k _ _ x
    constructor
    · intro h
      have h3 : (3 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3
      have hx : (x-1)^3 = 0 := by
        linear_combination h + (x-x^2) * h3
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hx)
    · rintro rfl
      exact one_pow _
  · intro a b g s ha hb hg hs
    have : a = 1 := by omega
    subst a
    omega
