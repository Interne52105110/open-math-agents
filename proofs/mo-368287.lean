import OMAStatements.S_mo_368287
import Mathlib

/-!
Part 1: U lies in W S iff the span of U is below W S iff adjoining U does not change W S, and a
submodule inclusion with equal finite ranks is an equality.
Part 2: take a subset S of least cost whose span contains U. If S had more than n elements, the
vectors indexed by S would be linearly dependent, so some V i would lie in the span of the others;
removing i keeps U in the span and strictly lowers the cost (all costs are positive), a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_368287.main := by
  intro n N v u c hc V U W cost
  classical
  refine ⟨fun S => ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem U (W S)).2 h)]
  · have heq := Submodule.eq_of_le_of_finrank_eq
      (le_sup_left : W S ≤ W S ⊔ Submodule.span ℝ {U}) h.symm
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self U)
  · obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun T => U ∈ W T)) cost
      ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    rw [Finset.mem_filter] at hSmem
    refine ⟨S, ?_, hSmem.2, fun T hT => hSmin T (Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩)⟩
    by_contra hcard
    rw [not_le] at hcard
    have hnli : ¬ LinearIndependent ℝ (fun i : S => V i) := by
      intro hli
      have := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, Module.finrank_fin_fun] at this
      omega
    rw [linearIndependent_iff_notMem_span] at hnli
    simp only [not_forall, not_not] at hnli
    obtain ⟨⟨i, hi⟩, hspan⟩ := hnli
    have hsub : (fun j : S => V j) '' (Set.univ \ {⟨i, hi⟩}) ⊆
        V '' ((S.erase i : Finset (Fin N)) : Set (Fin N)) := by
      rintro _ ⟨⟨j, hj⟩, hj', rfl⟩
      refine ⟨j, ?_, rfl⟩
      simp only [Set.mem_sdiff,Set.mem_univ, Set.mem_singleton_iff, true_and] at hj'
      exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hj' (Subtype.ext h), hj⟩)
    have hVi : V i ∈ W (S.erase i) := Submodule.span_mono hsub hspan
    have hle : W S ≤ W (S.erase i) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      by_cases hji : j = i
      · subst hji
        exact hVi
      · exact Submodule.subset_span
          ⟨j, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hji, Finset.mem_coe.1 hj⟩), rfl⟩
    have hcost : ∑ x ∈ S, c x ≤ ∑ x ∈ S.erase i, c x :=
      hSmin (S.erase i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle hSmem.2⟩)
    have h1 := Finset.sum_erase_add S c hi
    have h2 := hc i
    omega
  · intro hex
    obtain ⟨S, _, hS, _⟩ := hex
    have hle : W S ≤ W Finset.univ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, _, rfl⟩
      exact Submodule.subset_span ⟨j, Finset.mem_coe.2 (Finset.mem_univ j), rfl⟩
    exact hle hS
