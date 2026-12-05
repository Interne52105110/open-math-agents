import OMAStatements.S_mo_300704
import Mathlib

/-!
Compare components: (-y, -x) = (x, y) means -y = x and -x = y, which is y = -x. Double negation
gives the second part, and the first component recovers z from (z, -z).
-/

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.mk.injEq]
    constructor
    · rintro ⟨_, h2⟩
      exact h2.symm
    · rintro rfl
      exact ⟨neg_neg x, rfl⟩
  · rw [neg_neg, neg_neg]
  · intro a b h
    exact congrArg Prod.fst h
