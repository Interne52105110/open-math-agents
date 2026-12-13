import OMAStatements.S_mo_186534
import Mathlib

/-!
Test the two extreme starts for the second interval. The resulting
intervals are disjoint, so their lengths add.
-/

open Set MeasureTheory OMA.S_mo_186534 in
theorem OMA.solution : type_of% @OMA.S_mo_186534.main := by
  intro L h₂ h₃
  have he : eligible L = Ico 0 (L-2) ∪ Ioc 1 (L-1) := by
    ext x
    constructor
    · rintro ⟨⟨hx, hx'⟩, y, ⟨hy, hy'⟩, h | h⟩
      · exact Or.inr ⟨by linarith, hx'⟩
      · exact Or.inl ⟨hx, by linarith⟩
    · rintro (⟨hx, hx'⟩ | ⟨hx, hx'⟩)
      · exact ⟨⟨hx, by linarith⟩, L-1, ⟨by linarith, le_rfl⟩, Or.inr (by linarith)⟩
      · exact ⟨⟨by linarith, hx'⟩, 0, ⟨le_rfl, by linarith⟩, Or.inl (by linarith)⟩
  have hd : Disjoint (Ico 0 (L-2)) (Ioc 1 (L-1)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    linarith [hx.2, hy.1]
  refine ⟨he, ?_⟩
  rw [he, measure_union hd measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring
