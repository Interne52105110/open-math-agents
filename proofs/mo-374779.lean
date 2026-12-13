import OMAStatements.S_mo_374779
import Mathlib

/-!
Use Schröder–Bernstein for mutual embeddings and Cantor's diagonal set
for the strict inequality with the power set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_374779.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β
    constructor
    · rintro ⟨⟨f⟩, ⟨g⟩⟩
      exact Function.Embedding.antisymm f g
    · rintro ⟨e⟩
      exact ⟨⟨e.toEmbedding⟩, ⟨e.symm.toEmbedding⟩⟩
  · intro α
    refine ⟨⟨⟨fun a => {a}, ?_⟩⟩, ⟨?_⟩⟩
    · intro a b h
      exact Set.singleton_injective h
    · intro e
      obtain ⟨a, ha⟩ := e.surjective {x | x ∉ e x}
      have h : a ∈ e a ↔ a ∉ e a := Set.ext_iff.mp ha a
      exact iff_not_self h
  · intro α h
    exact h.2.false (Equiv.refl α)
  · rintro α β ⟨⟨f⟩, h⟩ ⟨⟨g⟩, _⟩
    exact (Function.Embedding.antisymm f g).elim h.false
