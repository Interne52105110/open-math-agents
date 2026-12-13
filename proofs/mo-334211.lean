import OMAStatements.S_mo_334211
import Mathlib

/-!
Removing zero from the compact unit interval gives an inclusion whose range cannot be closed by connectedness.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334211.main) := by
  intro H
  let B : Set unitInterval := {0}
  have hB : IsClosed B := isClosed_singleton
  have hp := H unitInterval ∅ B isClosed_empty hB (Set.empty_subset _)
  let j : unitInterval → ↥((∅ : Set unitInterval)ᶜ) := fun x => ⟨x, by simp⟩
  have hj : Continuous j := continuous_id.subtype_mk _
  have hc := hp.isClosed_range.preimage hj
  have hb : IsClosed Bᶜ := by
    convert hc using 1
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, hy⟩
      have e : y.val = x := congrArg Subtype.val hy
      rw [← e]
      exact y.property
  have hh : IsClopen B := ⟨hB, isClosed_compl_iff.mp hb⟩
  rcases isClopen_iff.mp hh with h | h
  · exact Set.singleton_ne_empty _ h
  · have hm : (1 : unitInterval) ∈ B := by rw [h]; exact Set.mem_univ _
    exact one_ne_zero hm
