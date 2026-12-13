import OMAStatements.S_mo_441589
import Mathlib

/-!
The row and column meet just at the given cell. Their union bounds
the hook, and transposition exchanges the two lengths.
-/

open OMA.S_mo_441589 in
theorem OMA.solution : type_of% @OMA.S_mo_441589.main := by
  intro μ i j h
  have hr := YoungDiagram.mem_iff_lt_rowLen.mp h
  have hc := YoungDiagram.mem_iff_lt_colLen.mp h
  have hu : μ.row i ∪ μ.col j ⊆ μ.cells := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (YoungDiagram.mem_row_iff.mp hx).1
    · exact (YoungDiagram.mem_col_iff.mp hx).1
  have he : μ.row i ∩ μ.col j = {(i, j)} := by
    ext x
    rw [Finset.mem_inter, YoungDiagram.mem_row_iff, YoungDiagram.mem_col_iff,
      Finset.mem_singleton]
    exact ⟨fun p => Prod.ext p.1.2 p.2.2, by rintro rfl; exact ⟨⟨h, rfl⟩, h, rfl⟩⟩
  have hb := Finset.card_le_card hu
  have ha := Finset.card_union_add_card_inter (μ.row i) (μ.col j)
  rw [he, Finset.card_singleton, ← μ.rowLen_eq_card, ← μ.colLen_eq_card] at ha
  change (μ.row i ∪ μ.col j).card ≤ μ.card at hb
  simp only [hookLen, armLen, legLen, YoungDiagram.rowLen_transpose,
    YoungDiagram.colLen_transpose]
  exact ⟨True.intro, True.intro, congrArg (· + 1) (Nat.add_comm _ _), by omega, by omega⟩
