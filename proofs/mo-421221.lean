import OMAStatements.S_mo_421221
import Mathlib

/-!
Translate both bounds by the ordinal-cardinal adjunction.
If the comparison fails, the larger cardinal itself separates the ordinals.
-/

theorem OMA.solution : type_of% @OMA.S_mo_421221.main := by
  intro γ δ
  simp only [Cardinal.lt_ord, Cardinal.ord_le]
  constructor
  · rintro h ⟨κ, hδ, hγ⟩
    exact hδ.not_ge (hγ.trans h)
  · intro h
    exact le_of_not_gt fun hlt => h ⟨γ.card, hlt, le_rfl⟩
