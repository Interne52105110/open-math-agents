import OMAStatements.S_mo_145391
import Mathlib

/-!
By Hall's marriage theorem the counting condition is equivalent to an injective choice function
`g` with `g v ∈ choices v`. Such a function is automatically a graph homomorphism lying over
`f`, by the two hypotheses on the choice sets; conversely the underlying function of a
homomorphism as in the statement is such a choice function.
-/

theorem OMA.solution : type_of% @OMA.S_mo_145391.main := by
  intro V W X _ _ G H K f π choices h1 h2
  rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
  constructor
  · rintro ⟨g, hg, hmem⟩
    exact ⟨⟨g, fun {u v} huv => h2 u v huv (g u) (hmem u) (g v) (hmem v)⟩, hg, hmem,
      fun v => h1 v (g v) (hmem v)⟩
  · rintro ⟨g, hg, hmem, -⟩
    exact ⟨g, hg, hmem⟩
