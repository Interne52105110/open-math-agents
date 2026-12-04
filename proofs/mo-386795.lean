import OMAStatements.S_mo_386795
import Mathlib

/-! A space is Noetherian exactly when every open subset is compact, and compactness of an open set
is the finite subcover property for families of open sets. -/

theorem OMA.solution : type_of% @OMA.S_mo_386795.main := by
  intro X _
  rw [TopologicalSpace.noetherianSpace_iff_opens]
  constructor
  · intro h P ι Q hsub
    exact (h P).elim_finite_subcover (fun i => (Q i : Set X)) (fun i => (Q i).isOpen) hsub
  · intro h s
    rw [isCompact_iff_finite_subcover]
    intro ι U hU hsub
    exact h s ι (fun i => ⟨U i, hU i⟩) hsub
