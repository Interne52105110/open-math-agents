import OMAStatements.S_mo_285931
import Mathlib

/-!
A finite type admits only surjective self-embeddings. Removing one point preserves infinite cardinality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_285931.main := by
  intro α
  classical
  constructor
  · intro h s hs
    refine ⟨fun e => hs.2 ?_⟩
    intro x _
    obtain ⟨y, rfl⟩ := Finite.surjective_of_injective
      (Subtype.val_injective.comp e.injective) x
    exact (e y).property
  · intro h
    by_contra hn
    have : Infinite α := ⟨hn⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty α)
    let s : Finset α := {x}
    obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_compl_finset_of_infinite s).symm
    exact (h (↑s)ᶜ ⟨Set.subset_univ _, fun k => k (Set.mem_univ x) (by simp [s])⟩).false e
