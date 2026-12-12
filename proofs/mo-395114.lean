import OMAStatements.S_mo_395114
import Mathlib

/-!
The property is equivalent to Mathlib's `BaireMeasurableSet` (equal to an open set modulo a
meagre set, `BaireMeasurableSet.iff_residualEq_isOpen`), which is a σ-algebra containing the
open sets.
-/

theorem OMA.solution : type_of% @OMA.S_mo_395114.main := by
  intro X _
  have key : ∀ A : Set X, OMA.S_mo_395114.HasBaireProperty A ↔ BaireMeasurableSet A := by
    intro A
    unfold OMA.S_mo_395114.HasBaireProperty
    rw [BaireMeasurableSet.iff_residualEq_isOpen]
    constructor
    · rintro ⟨U, hU, h⟩
      refine ⟨U, hU, ?_⟩
      rw [Filter.eventuallyEq_set]
      filter_upwards [h] with x hx
      rw [Set.mem_compl_iff, Set.mem_symmDiff] at hx
      tauto
    · rintro ⟨U, hU, h⟩
      refine ⟨U, hU, ?_⟩
      rw [Filter.eventuallyEq_set] at h
      filter_upwards [h] with x hx
      rw [Set.mem_compl_iff, Set.mem_symmDiff]
      tauto
  refine ⟨fun U hU => (key U).2 hU.baireMeasurableSet,
    fun A hA => (key _).2 ((key A).1 hA).compl, fun A hA => ?_⟩
  exact (key _).2 (BaireMeasurableSet.iUnion fun n => (key _).1 (hA n))
