import OMAStatements.S_arxiv_1804_07146
import Mathlib

/-!
In a commutative group the product of a word depends only on the multiset of its letters.
Sending a word `w` to the multiset of its values gives an element of `Sym (Fin k ⊕ Fin k) ℓ`, so
the set of word products is contained in the image of that finite type, whose cardinality is
`(2 * k + ℓ - 1).choose ℓ` by stars and bars (`Sym.card_sym_eq_choose`).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07146.main := by
  intro G _ k ℓ g
  classical
  have hsub : OMA.S_arxiv_1804_07146.wordProducts g ℓ ⊆
      (Finset.univ : Finset (Sym (Fin k ⊕ Fin k) ℓ)).image
        (fun s : Sym (Fin k ⊕ Fin k) ℓ => (s.1.map (Sum.elim g (fun j => (g j)⁻¹))).prod) := by
    intro x hx
    unfold OMA.S_arxiv_1804_07146.wordProducts at hx
    rw [Finset.mem_image] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Finset.mem_image]
    refine ⟨⟨Finset.univ.val.map w, by simp⟩, Finset.mem_univ _, ?_⟩
    simp [Finset.prod_eq_multiset_prod]
    rfl
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = Fintype.card (Sym (Fin k ⊕ Fin k) ℓ) := Finset.card_univ
    _ = _ := by rw [Sym.card_sym_eq_choose, Fintype.card_sum, Fintype.card_fin, two_mul]
