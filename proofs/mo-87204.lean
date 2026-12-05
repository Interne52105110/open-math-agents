import OMAStatements.S_mo_87204
import Mathlib

/-!
UM X is closed under complements and countable unions (approximate each set by a Baire set up
to a null set), so it is a sigma-algebra. For products, the projections are Baire measurable,
push the measure forward to each factor, approximate there, and pull back: the symmetric
difference of the products lies in the union of the two pulled-back null sets.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_87204.main := by
  refine ⟨?_, ?_⟩
  · intro X _ _
    refine ⟨{ MeasurableSet' := (fun S => S ∈ OMA.S_mo_87204.UM X)
              measurableSet_empty := ?_
              measurableSet_compl := ?_
              measurableSet_iUnion := ?_ }, fun S => Iff.rfl⟩
    · intro μ _
      refine ⟨∅, @MeasurableSet.empty X (OMA.S_mo_87204.Ba X), ?_⟩
      rw [symmDiff_self, Set.bot_eq_empty, measure_empty]
    · intro S hS μ hμ
      obtain ⟨T, hT, h0⟩ := hS μ hμ
      refine ⟨Tᶜ, hT.compl, ?_⟩
      rw [compl_symmDiff_compl]
      exact h0
    · intro f hf μ hμ
      choose T hT h0 using fun n => hf n μ hμ
      refine ⟨⋃ n, T n, MeasurableSet.iUnion hT, ?_⟩
      refine measure_mono_null ?_ (measure_iUnion_null h0)
      intro x hx
      simp only [Set.mem_symmDiff, Set.mem_iUnion] at hx ⊢
      rcases hx with ⟨⟨n, hn⟩, hx⟩ | ⟨⟨n, hn⟩, hx⟩
      · exact ⟨n, Or.inl ⟨hn, fun h => hx ⟨n, h⟩⟩⟩
      · exact ⟨n, Or.inr ⟨hn, fun h => hx ⟨n, h⟩⟩⟩
  · intro X Y _ _ _ _
    refine ⟨inferInstance, ?_⟩
    intro S₀ hS₀ S₁ hS₁ μ hμ
    have hfst : @Measurable (X × Y) X (OMA.S_mo_87204.Ba (X × Y)) (OMA.S_mo_87204.Ba X)
        Prod.fst := by
      refine @measurable_generateFrom (X × Y) X (OMA.S_mo_87204.Ba (X × Y))
        (OMA.S_mo_87204.Z X) Prod.fst ?_
      rintro t ⟨f, hf, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨fun p => f p.1, hf.comp continuous_fst, rfl⟩
    have hsnd : @Measurable (X × Y) Y (OMA.S_mo_87204.Ba (X × Y)) (OMA.S_mo_87204.Ba Y)
        Prod.snd := by
      refine @measurable_generateFrom (X × Y) Y (OMA.S_mo_87204.Ba (X × Y))
        (OMA.S_mo_87204.Z Y) Prod.snd ?_
      rintro t ⟨f, hf, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨fun p => f p.2, hf.comp continuous_snd, rfl⟩
    have hν₀ : @IsProbabilityMeasure X (OMA.S_mo_87204.Ba X)
        (@Measure.map (X × Y) X (OMA.S_mo_87204.Ba (X × Y)) (OMA.S_mo_87204.Ba X) Prod.fst μ) :=
      ⟨by rw [Measure.map_apply hfst MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
    have hν₁ : @IsProbabilityMeasure Y (OMA.S_mo_87204.Ba Y)
        (@Measure.map (X × Y) Y (OMA.S_mo_87204.Ba (X × Y)) (OMA.S_mo_87204.Ba Y) Prod.snd μ) :=
      ⟨by rw [Measure.map_apply hsnd MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
    obtain ⟨T₀, hT₀, h0⟩ := hS₀ _ hν₀
    obtain ⟨T₁, hT₁, h1⟩ := hS₁ _ hν₁
    have e0 : μ (Prod.fst ⁻¹' symmDiff S₀ T₀) = 0 :=
      le_antisymm ((Measure.le_map_apply ⟨Prod.fst, hfst, Filter.EventuallyEq.rfl⟩ _).trans h0.le) zero_le
    have e1 : μ (Prod.snd ⁻¹' symmDiff S₁ T₁) = 0 :=
      le_antisymm ((Measure.le_map_apply ⟨Prod.snd, hsnd, Filter.EventuallyEq.rfl⟩ _).trans h1.le) zero_le
    refine ⟨T₀ ×ˢ T₁, (hfst hT₀).inter (hsnd hT₁), ?_⟩
    refine measure_mono_null ?_ (measure_union_null e0 e1)
    intro p hp
    simp only [Set.mem_symmDiff, Set.mem_prod, Set.mem_union, Set.mem_preimage] at hp ⊢
    tauto
