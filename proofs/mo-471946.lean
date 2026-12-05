import OMAStatements.S_mo_471946
import Mathlib

/-!
For the observation topology the set {true} is open, so it and its complement {false} are
Borel; hence every subset of Bool is Borel (Bool is finite). The set {false} is closed (its
complement {true} is open), and a continuous real function must take the same value at false
and true, since the preimage of the open set {f true}ᶜ is open. The indicator map
X = decide (· ∈ E) has preimages E and Eᶜ of the singletons, which gives the last part.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_471946.main := by
  let _ : TopologicalSpace Bool := OMA.S_mo_471946.observationTopology
  let _ : MeasurableSpace Bool := borel Bool
  have hopen : IsOpen ({true} : Set Bool) := fun _ => Set.mem_singleton true
  have hmeas1 : MeasurableSet ({true} : Set Bool) :=
    MeasurableSpace.measurableSet_generateFrom hopen
  have hsing : ∀ b : Bool, MeasurableSet ({b} : Set Bool) := by
    intro b
    cases b
    · have h : ({false} : Set Bool) = {true}ᶜ := by
        ext b
        cases b <;> simp
      rw [h]
      exact hmeas1.compl
    · exact hmeas1
  have hall : ∀ s : Set Bool, MeasurableSet s := by
    intro s
    rw [← Set.biUnion_of_singleton s]
    exact (Set.toFinite s).measurableSet_biUnion fun b _ => hsing b
  refine ⟨hall, ⟨⟨fun h => (h (Set.mem_singleton false)).elim⟩, by simp, ?_⟩, ?_⟩
  · intro f hf
    by_contra hne
    exact (hf.isOpen_preimage ({f true}ᶜ : Set ℝ) isOpen_compl_singleton hne) rfl
  · intro Ω _ P _ E _ hE X
    have hT : X ⁻¹' {true} = E := by
      ext ω
      simp [X]
    have hF : X ⁻¹' {false} = Eᶜ := by
      ext ω
      simp [X]
    have hX : Measurable X := by
      apply measurable_to_countable'
      intro b
      cases b
      · rw [hF]
        exact hE.compl
      · rw [hT]
        exact hE
    refine ⟨hX, Measure.isProbabilityMeasure_map hX.aemeasurable, ?_, ?_⟩
    · rw [Measure.map_apply hX (hsing true), hT]
    · rw [Measure.map_apply hX (hsing false), hF]
