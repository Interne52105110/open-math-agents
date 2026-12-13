import OMAStatements.S_mo_421717
import Mathlib

/-!
A zero constant term gives a root at zero. With constant term one,
completing the square excludes rational roots in both cases.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_421717.main := by
  intro a b ha hb
  have hd : (X ^ 2 + C a * X + C b).natDegree = 2 := by
    simpa using natDegree_quadratic (b := a) (c := b) (one_ne_zero : (1 : ℚ) ≠ 0)
  constructor
  · intro h
    rcases hb with rfl | h1
    · exact False.elim (h.not_isRoot_of_natDegree_ne_one (by omega) (x := 0)
        (by simp [IsRoot]))
    · exact h1
  · intro h
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
    intro x hx
    simp [IsRoot, h] at hx
    rcases ha with rfl | rfl <;> nlinarith [sq_nonneg (2 * x + 1)]
