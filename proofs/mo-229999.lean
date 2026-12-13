import OMAStatements.S_mo_229999
import Mathlib

/-!
Erase A and insert the previously absent B. This preserves the size.
Each element formerly covered by A is now covered by B.
-/

theorem OMA.solution : type_of% @OMA.S_mo_229999.main := by
  intro S inst I R A B hR hA hB hBR hAB
  have hne : A ≠ B := fun h => hBR (h ▸ hA)
  have hout : B ∉ R.erase A := fun h => hBR (Finset.mem_of_mem_erase h)
  refine ⟨insert B (R.erase A), Finset.insert_subset hB ((Finset.erase_subset _ _).trans hR),
    ?_, ?_, Finset.mem_insert_self _ _, ?_⟩
  · rw [Finset.card_insert_of_notMem hout, Finset.card_erase_add_one hA]
  · simp [hne]
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
    apply Finset.mem_biUnion.mpr
    by_cases h : C = A
    · subst C
      exact ⟨B, Finset.mem_insert_self _ _, hAB hxC⟩
    · exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hC⟩), hxC⟩
