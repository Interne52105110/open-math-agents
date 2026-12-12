import OMAStatements.S_mo_358665
import Mathlib

/-!
Since G is fully faithful, the counit is an isomorphism. By the triangle identity
F η_X ≫ ε_{F X} = 𝟙, so F η_X is an isomorphism, and F reflects isomorphisms, so η_X is an
isomorphism. Hence the adjunction is an equivalence with functor F.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_358665.main := by
  intro C D _ _ F G adj _ _ _
  have : ∀ X, IsIso (adj.unit.app X) := fun X => isIso_of_reflects_iso _ F
  exact adj.toEquivalence.isEquivalence_functor
