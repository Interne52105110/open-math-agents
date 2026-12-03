import OMAStatements.S_mo_260297
import Mathlib

/-!
Part 1: Mathlib's bound `μH[d] s ≤ liminf (∑ i, ediam (t n i) ^ d)` for covers of vanishing
diameter; each sum is at most `m n * r n ^ α ≤ C`.
Part 2: `K = [0,1] × T` with `T = {0} ∪ {1/(n+1)}` is compact. It is a countable union of
isometric copies of `[0,1]`, so `dimH K ≤ 1`; it contains infinitely many disjoint such
segments of `μH[1]`-measure `1`, so `μH[1] K = ⊤`, which also gives `dimH K ≥ 1`.
-/

open Set Filter MeasureTheory MeasureTheory.Measure Topology in
theorem OMA.solution : type_of% @OMA.S_mo_260297.main := by
  constructor
  · intro X _ _ _ α K C m r U hr hU hK hC
    refine (hausdorffMeasure_le_liminf_sum (α : ℝ) K r hr U (Eventually.of_forall hU)
      (Eventually.of_forall hK)).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
    calc ∑ i, Metric.ediam (U n i) ^ (α : ℝ) ≤ ∑ _i : Fin (m n), r n ^ (α : ℝ) :=
          Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hU n i) (NNReal.coe_nonneg α)
      _ = (m n : ENNReal) * r n ^ (α : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ C := hC n
  · have hc : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨T, hTc, hTcount, hcT⟩ : ∃ T : Set ℝ, IsCompact T ∧ T.Countable ∧
        ∀ n : ℕ, 1 / ((n : ℝ) + 1) ∈ T :=
      ⟨_, hc.isCompact_insert_range, (countable_range _).insert 0,
        fun n => mem_insert_of_mem _ (mem_range_self n)⟩
    have hiso : ∀ y : ℝ, Isometry (fun x : ℝ => (x, y)) := fun _ =>
      Isometry.of_dist_eq fun _ _ => dist_prod_same_right
    have hseg : ∀ y : ℝ, hausdorffMeasure (1 : ℝ) ((fun x : ℝ => (x, y)) '' Icc 0 1) = 1 :=
      fun y => by
        rw [(hiso y).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real,
          Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
    have hsub : ∀ y ∈ T, (fun x : ℝ => (x, y)) '' Icc 0 1 ⊆ Icc (0 : ℝ) 1 ×ˢ T := by
      rintro y hy _ ⟨x, hx, rfl⟩
      exact ⟨hx, hy⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ =>
        (fun x : ℝ => (x, 1 / ((n : ℝ) + 1))) '' Icc 0 1) := by
      intro i j hij
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x, _, rfl⟩ ⟨x', _, h⟩
      have h2 := (Prod.mk.inj h).2
      rw [one_div, one_div, inv_inj, _root_.add_left_inj, Nat.cast_inj] at h2
      exact hij h2.symm
    have hmeas : ∀ n : ℕ, MeasurableSet ((fun x : ℝ => (x, 1 / ((n : ℝ) + 1))) '' Icc 0 1) :=
      fun n => (isCompact_Icc.image (hiso _).continuous).isClosed.measurableSet
    have htop : hausdorffMeasure (1 : ℝ) (Icc (0 : ℝ) 1 ×ˢ T) = ⊤ := by
      refine top_unique ?_
      calc (⊤ : ENNReal) = ∑' _n : ℕ, (1 : ENNReal) :=
            (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
        _ = ∑' n : ℕ, hausdorffMeasure (1 : ℝ)
              ((fun x : ℝ => (x, 1 / ((n : ℝ) + 1))) '' Icc 0 1) := by simp only [hseg]
        _ = hausdorffMeasure (1 : ℝ)
              (⋃ n : ℕ, (fun x : ℝ => (x, 1 / ((n : ℝ) + 1))) '' Icc 0 1) :=
            (measure_iUnion hdisj hmeas).symm
        _ ≤ _ := measure_mono (iUnion_subset fun n => hsub _ (hcT n))
    have hcover : Icc (0 : ℝ) 1 ×ˢ T ⊆ ⋃ y ∈ T, (fun x : ℝ => (x, y)) '' Icc 0 1 := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact mem_biUnion hy ⟨x, hx, rfl⟩
    refine ⟨Icc 0 1 ×ˢ T, isCompact_Icc.prod hTc, le_antisymm ?_ ?_, htop⟩
    · calc dimH (Icc (0 : ℝ) 1 ×ˢ T)
          ≤ dimH (⋃ y ∈ T, (fun x : ℝ => (x, y)) '' Icc 0 1) := dimH_mono hcover
        _ = ⨆ y ∈ T, dimH ((fun x : ℝ => (x, y)) '' Icc 0 1) :=
            dimH_bUnion hTcount (fun y => (fun x : ℝ => (x, y)) '' Icc 0 1)
        _ ≤ 1 := iSup₂_le fun y _ =>
            ((hiso y).dimH_image _).trans_le ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)
    · have h1 := le_dimH_of_hausdorffMeasure_eq_top (d := 1) (by rw [NNReal.coe_one]; exact htop)
      rwa [ENNReal.coe_one] at h1
