import OMAStatements.S_mo_158406
import Mathlib

/-!
Both maps pull finite sets back to finite sets by injectivity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_158406.main := by
  intro X Y _ _ hx hy e
  refine ⟨⟨e, ?_, ?_⟩, rfl⟩
  · apply continuous_iff_isClosed.mpr
    intro s hs
    apply (hx _).mpr
    rcases (hy s).mp hs with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (h.preimage e.injective.injOn)
  · apply continuous_iff_isClosed.mpr
    intro s hs
    apply (hy _).mpr
    rcases (hx s).mp hs with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (h.preimage e.symm.injective.injOn)
