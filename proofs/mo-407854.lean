import OMAStatements.S_mo_407854
import Mathlib

/-!
Use quotient induction for surjectivity. Precomposition is the inverse of the lift equivalence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_407854.main := by
  intro G _
  refine ⟨?_, Abelianization.ker_of G, ?_⟩
  · intro y
    exact QuotientGroup.induction_on y fun x => ⟨x, rfl⟩
  · intro A _
    exact (Abelianization.lift (G := G) (A := A)).symm.bijective
