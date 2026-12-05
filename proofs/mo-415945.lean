import OMAStatements.S_mo_415945
import Mathlib

/-!
Every infinite place of ℚ is real, so a complex place of L would be ramified over ℚ.
A ramified place has a stabilizer of order 2 in the Galois group, forcing the order of the
Galois group to be even, which contradicts the hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_mo_415945.main := by
  intro L _ _ _ hodd
  refine ⟨fun w => ?_⟩
  by_contra hw
  have hu : ¬ NumberField.InfinitePlace.IsUnramified ℚ w := by
    rw [NumberField.InfinitePlace.isUnramified_iff]
    rintro (h | h)
    · exact hw h
    · exact (NumberField.InfinitePlace.not_isComplex_iff_isReal.2
        (NumberField.IsTotallyReal.isReal _)) h
  exact (Nat.not_even_iff_odd.2 hodd)
    (NumberField.InfinitePlace.even_nat_card_aut_of_not_isUnramified hu)
