import OMAStatements.S_mo_41809
import Mathlib

/-!
The image is clopen. Compactness makes the punctured fiber closed, so density forces the fiber to miss Z. Then Z is empty.
-/

theorem OMA.solution : type_of% @OMA.S_mo_41809.main := by
  intro X S _ _ _ f hf Z hZ ho
  have hc : IsClopen (f '' Z) := by
    refine ⟨hf.isClosedMap Z hZ, ?_⟩
    rw [← Set.range_domRestrict]
    exact ho.isOpen_range
  have h : Z = ∅ ∨ f '' Z = Set.univ := by
    rcases Z.eq_empty_or_nonempty with e | ne
    · exact Or.inl e
    exact Or.inr (hc.eq_univ (ne.image f))
  refine ⟨h, ?_⟩
  intro _ hn s hk hd
  rw [hk.isClosed.closure_eq] at hd
  rcases h with e | e
  · apply hn
    have hz : IsClosed Zᶜ := by simp [e]
    exact hf.comp hz.isClosedEmbedding_subtypeVal.isProperMap
  have hs : s ∈ f '' Z := by rw [e]; exact Set.mem_univ s
  obtain ⟨x, hx, ex⟩ := hs
  exact (hd (show x ∈ f ⁻¹' {s} from ex)).1 hx
