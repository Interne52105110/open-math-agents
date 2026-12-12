import OMAStatements.S_mo_66593
import Mathlib

/-!
Every fixed point below a supremum lies below its image by monotonicity.
Idempotence identifies the fixed points with the range.
-/

theorem OMA.solution : type_of% @OMA.S_mo_66593.main := by
  intro α _ I h m e
  refine ⟨?_, ?_, ?_⟩
  · ext x
    exact ⟨fun hx => ⟨x, hx⟩, by rintro ⟨y, rfl⟩; exact e y⟩
  · intro S hs
    apply le_antisymm (h _)
    exact sSup_le fun x hx => (show I x = x from hs hx).symm.le.trans (m (le_sSup hx))
  · intro hm x y hx hy
    exact ⟨le_antisymm (h _) (sup_le (hx.symm.le.trans (m le_sup_left))
      (hy.symm.le.trans (m le_sup_right))), by rw [hm, hx, hy]⟩
