import OMAStatements.S_mo_441396
import Mathlib

/-!
A countable set is Lebesgue null, and it is a countable union of singletons, each compact
and null, hence meagre. So countable sets are null and meagre, and both axioms imply `AX`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_441396.main := by
  have h1 : ∀ S : Set ℝ, S.Countable → MeasureTheory.volume S = 0 ∧ IsMeagre S := by
    intro S hS
    refine ⟨hS.measure_zero MeasureTheory.volume, ?_⟩
    have h := isMeagre_biUnion hS (f := fun x : ℝ => ({x} : Set ℝ))
      (fun x _ => IsMeagre.of_isSigmaCompact_null (μ := MeasureTheory.volume)
        isCompact_singleton.isSigmaCompact ((Set.countable_singleton x).measure_zero _))
    rwa [Set.biUnion_of_singleton] at h
  refine ⟨h1, ?_, ?_⟩
  · intro hN f hf
    exact hN f (fun x => (h1 _ (hf x)).1)
  · intro hM f hf
    exact hM f (fun x => (h1 _ (hf x)).2)
