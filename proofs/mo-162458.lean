import OMAStatements.S_mo_162458
import Mathlib

/-!
A set disjoint from itself is empty, so the unit interval would be contained in the
null set C, contradicting volume [0, 1] = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_162458.main := by
  rintro ⟨A, B, C, hd, rfl, hsub, hC⟩
  have hA : A = ∅ := disjoint_self.1 hd
  rw [hA, Set.empty_union, Set.empty_union] at hsub
  have h := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  rw [hC, Real.volume_Icc] at h
  simp at h
