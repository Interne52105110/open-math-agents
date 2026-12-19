import OMAStatements.S_mo_18981
import Mathlib

/-!
Fine partitions: take a finite subcover of K by the gauge neighbourhoods of points t of K,
make each tag its own cell together with the points of K outside t that are first covered
by its neighbourhood. Gauge limit: the gauge at y is the set where the integrand differs from
its value at y by less than eta; each cell then contributes at most eta times its measure.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_18981.main := by
  intro G _ _ _ _ _ _ _ μ _ K hK
  have hKc : IsClosed K := hK.isClosed
  refine ⟨?_, ?_⟩
  · intro d hd
    obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover d (fun x _ => (hd x).1.mem_nhds (hd x).2)
    let e := t.equivFin
    let x : Fin t.card → G := fun i => (e.symm i : G)
    have hxinj : Function.Injective x := fun i j h => e.symm.injective (Subtype.ext h)
    have hxK : ∀ i, x i ∈ K := fun i => htK _ (e.symm i).2
    have hrange : ∀ y, y ∈ t → ∃ i, x i = y := fun y hy => ⟨e ⟨y, hy⟩, by simp [x]⟩
    let B : Fin t.card → Set G := fun i =>
      {x i} ∪ (((K ∩ d (x i)) \ Set.range x) \ (⋃ j, ⋃ (_ : j < i), d (x j)))
    refine ⟨t.card, x, B, ?_⟩
    unfold OMA.S_mo_18981.Fine
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have h1 : MeasurableSet (Set.range x) := (Set.finite_range x).measurableSet
      exact (measurableSet_singleton _).union
        (((hKc.measurableSet.inter (hd (x i)).1.measurableSet).diff h1).diff
          (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => (hd (x j)).1.measurableSet))
    · have key : ∀ i j : Fin t.card, i < j → ∀ y, y ∈ B i → y ∈ B j → False := by
        intro i j hij y hi hj
        rcases hi with hi | ⟨⟨⟨_, hdi⟩, hri⟩, _⟩ <;> rcases hj with hj | ⟨⟨_, hrj⟩, huj⟩
        · exact absurd (hxinj ((Set.mem_singleton_iff.1 hi).symm.trans
            (Set.mem_singleton_iff.1 hj))) hij.ne
        · exact hrj (Set.mem_range.2 ⟨i, (Set.mem_singleton_iff.1 hi).symm⟩)
        · exact hri (Set.mem_range.2 ⟨j, (Set.mem_singleton_iff.1 hj).symm⟩)
        · exact huj (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hij, hdi⟩⟩)
      intro i j hij
      show Disjoint (B i) (B j)
      rw [Set.disjoint_left]
      intro y hi hj
      rcases hij.lt_or_gt with h | h
      · exact key i j h y hi hj
      · exact key j i h y hj hi
    · apply Set.Subset.antisymm
      · refine Set.iUnion_subset fun i => ?_
        rintro y (hy | ⟨⟨⟨hy, _⟩, _⟩, _⟩)
        · rw [Set.mem_singleton_iff.1 hy]
          exact hxK i
        · exact hy
      · intro y hy
        by_cases hr : y ∈ Set.range x
        · obtain ⟨i, rfl⟩ := hr
          exact Set.mem_iUnion.2 ⟨i, Set.mem_union_left _ (Set.mem_singleton _)⟩
        · obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 (hcov hy)
          obtain ⟨k, rfl⟩ := hrange z hz
          let S : Set (Fin t.card) := {j | y ∈ d (x j)}
          have hkS : k ∈ S := hyz
          let m := (wellFounded_lt (α := Fin t.card)).min S ⟨k, hkS⟩
          have hm : m ∈ S := (wellFounded_lt (α := Fin t.card)).min_mem S ⟨k, hkS⟩
          refine Set.mem_iUnion.2 ⟨m, Set.mem_union_right _ ⟨⟨⟨hy, hm⟩, hr⟩, ?_⟩⟩
          intro hu
          obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hu
          obtain ⟨hjm, hjy⟩ := Set.mem_iUnion.1 hj
          exact (wellFounded_lt (α := Fin t.card)).not_lt_min S hjy hjm
    · intro i
      refine ⟨Set.mem_union_left _ (Set.mem_singleton _), ?_⟩
      rintro y (hy | ⟨⟨⟨_, hy⟩, _⟩, _⟩)
      · rw [Set.mem_singleton_iff.1 hy]
        exact (hd (x i)).2
      · exact hy
  · intro f χ hf hfK hχ _ _ _ ε hε
    let g : G → ℂ := fun y => f y * star (χ y)
    have hg : Continuous g := hf.mul hχ.star
    have hgK : ∀ y, y ∉ K → g y = 0 := fun y hy => by simp [g, hfK y hy]
    have hgi : Integrable g μ :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hgK)
    have hμK : μ K < ⊤ := hK.measure_lt_top
    have hK0 : 0 ≤ μ.real K := measureReal_nonneg
    let η : ℝ := ε / (μ.real K + 1)
    have hη : 0 < η := div_pos hε (by linarith)
    refine ⟨fun y => {z | ‖g z - g y‖ < η}, fun y => ⟨?_, ?_⟩, ?_⟩
    · exact isOpen_lt (hg.sub continuous_const).norm continuous_const
    · show ‖g y - g y‖ < η
      rw [sub_self, norm_zero]
      exact hη
    · intro n x B hF
      obtain ⟨hBm, hBd, hBU, hxB⟩ := hF
      have hsub : ∀ i, B i ⊆ K := fun i => by
        rw [← hBU]
        exact Set.subset_iUnion B i
      have hBfin : ∀ i, μ (B i) < ⊤ := fun i => (measure_mono (hsub i)).trans_lt hμK
      have e1 : ∫ y, g y ∂μ = ∑ i, ∫ y in B i, g y ∂μ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hgK, ← hBU]
        exact integral_iUnion_fintype hBm hBd (fun _ => hgi.integrableOn)
      have e2 : ∀ i, μ.real (B i) • g (x i) = ∫ _ in B i, g (x i) ∂μ :=
        fun i => (setIntegral_const _).symm
      have e3 : ∀ i, ‖∫ _ in B i, g (x i) ∂μ - ∫ y in B i, g y ∂μ‖ ≤ η * μ.real (B i) := by
        intro i
        have hc : Integrable (fun _ : G => g (x i)) (μ.restrict (B i)) :=
          integrableOn_const (hBfin i).ne enorm_ne_top
        rw [← integral_sub hc hgi.integrableOn]
        refine norm_setIntegral_le_of_norm_le_const (hBfin i) fun z hz => ?_
        have h' : ‖g z - g (x i)‖ < η := (hxB i).2 hz
        rw [norm_sub_rev]
        exact h'.le
      have hsum : ∑ i, μ.real (B i) = μ.real K := by
        rw [← hBU, measureReal_iUnion_fintype hBd hBm (fun i => (hBfin i).ne)]
      show ‖(∑ i, μ.real (B i) • g (x i)) - ∫ y, g y ∂μ‖ < ε
      rw [e1, ← Finset.sum_sub_distrib]
      calc ‖∑ i, (μ.real (B i) • g (x i) - ∫ y in B i, g y ∂μ)‖
          ≤ ∑ i, ‖μ.real (B i) • g (x i) - ∫ y in B i, g y ∂μ‖ := norm_sum_le _ _
        _ ≤ ∑ i, η * μ.real (B i) := Finset.sum_le_sum fun i _ => by
            rw [e2 i]
            exact e3 i
        _ = η * μ.real K := by rw [← Finset.mul_sum, hsum]
        _ < ε := by
            show ε / (μ.real K + 1) * μ.real K < ε
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith), mul_add, mul_one]
            linarith
