import OMAStatements.S_mo_242657
import Mathlib

/-!
Coordinate vectors give disjoint balls. For smooth separation, refine the atlas
locally finitely and enumerate bumps in each chart. Combine each layer by a
smooth cutoff. The first layer attaining one locally kills every later term.
-/

open IsManifold ChartedSpace Set TopologicalSpace Function Filter OMA.S_mo_242657 in
open scoped Manifold ContDiff Topology in
theorem OMA.solution : type_of% @OMA.S_mo_242657.main := by
  classical
  have hn : ¬ SecondCountableTopology UncountableHilbert := by
    intro h
    let v : ℝ → UncountableHilbert := fun i => lp.single 2 i 1
    have hd : Pairwise (fun i j => Disjoint (Metric.ball (v i) (1/3)) (Metric.ball (v j) (1/3))) := by
      intro i j hij
      apply Metric.ball_disjoint_ball
      rw [dist_eq_norm]
      refine le_trans ?_ (lp.norm_apply_le_norm (by norm_num) (v i - v j) i)
      simp only [v, lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self, lp.single_apply_ne _ _ _ hij]
      norm_num
    exact not_countable (α := ℝ) (Pairwise.countable_of_isOpen_disjoint
      (s := fun i => Metric.ball (v i) (1/3)) hd (fun _ => Metric.isOpen_ball)
      (fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩))
  refine ⟨inferInstance, inferInstance, fun h => hn ?_, hn, ?_⟩
  · infer_instance
  intro E M _ _ _ _ _ _ _ _ _ ι U ho hu
  have localBump (W : Set M) (hw : IsOpen W) (x : M) (hx : x ∈ W) :
      ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧ (∀ y, 0 ≤ f y) ∧
        support f ⊆ W ∧ f =ᶠ[𝓝 x] 1 := by
    let c := chartAt E x
    have hc : x ∈ c.source := mem_chart_source E x
    obtain ⟨D, hd, hdx, hcl⟩ := normal_exists_closure_subset (show IsClosed ({x} : Set M) from isClosed_singleton)
      (hw.inter c.open_source) (singleton_subset_iff.mpr ⟨hx,hc⟩)
    have hD : x ∈ D := hdx (mem_singleton x)
    have ht := c.continuousAt_symm (c.map_source hc)
    have he : c.symm (c x) ∈ D := by rwa [c.left_inv hc]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ht (hd.mem_nhds he))
    let b : ContDiffBump (c x) := ⟨r/2, r, by linarith, by linarith⟩
    let f : M → ℝ := c.source.indicator (fun y => b (c y))
    have hs : support f ⊆ D := by
      intro y hy
      by_cases h : y ∈ c.source
      · have hb : c y ∈ support b := by
          change f y ≠ 0 at hy
          rwa [show f y = b (c y) from indicator_of_mem h _] at hy
        rw [b.support_eq] at hb
        have hmem : c.symm (c y) ∈ D := hball hb
        rwa [c.left_inv h] at hmem
      · exact False.elim (hy (indicator_of_notMem h _))
    refine ⟨f, ?_, ?_, hs.trans (subset_closure.trans (hcl.trans inter_subset_left)), ?_⟩
    · intro y
      by_cases h : y ∈ c.source
      · have hc' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c y :=
          contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) h
        apply (b.contDiff.contMDiff.contMDiffAt.comp y hc').congr_of_eventuallyEq
        filter_upwards [c.open_source.mem_nhds h] with z hz
        exact indicator_of_mem hz _
      · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
          (show y ∉ closure D from fun hy => h (hcl hy).2)] with z hz
        exact notMem_support.mp fun hz' => hz (subset_closure (hs hz'))
    · intro y
      exact indicator_nonneg (fun _ _ => b.nonneg) _
    · filter_upwards [c.open_source.mem_nhds hc, (c.continuousAt hc).eventually b.eventuallyEq_one]
        with y hy hy'
      exact (indicator_of_mem hy _).trans hy'
  obtain ⟨V, vo, vc, vf, vs⟩ := precise_refinement (fun x : M => (chartAt E x).source)
    (fun x => (chartAt E x).open_source) (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, mem_chart_source E x⟩)
  have layers (W : Set M) (hw : IsOpen W) :
      ∃ a : ℕ → M → ℝ, (∀ n, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (a n)) ∧
        (∀ n x, x ∉ W → a n x = 0) ∧ ∀ x ∈ W, ∃ n, a n =ᶠ[𝓝 x] 1 := by
    have charts (i : M) :
        ∃ g : ℕ → M → ℝ, (∀ n, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (g n)) ∧
          (∀ n y, 0 ≤ g n y) ∧ (∀ n, support (g n) ⊆ W ∩ V i) ∧
          ∀ x ∈ W ∩ V i, ∃ n, g n =ᶠ[𝓝 x] 1 := by
      let S := W ∩ V i
      rcases S.eq_empty_or_nonempty with h|h
      · change W ∩ V i = ∅ at h
        exact ⟨fun _ _ => 0, fun _ => contMDiff_const, fun _ _ => le_rfl,
          fun _ _ hx => (hx rfl).elim, by simp [h]⟩
      have : Nonempty S := h.to_subtype
      let c := chartAt E i
      have hl : IsLindelof S := by
        have hs : S ⊆ c.source := inter_subset_right.trans (vs i)
        have he : c.symm '' (c '' S) = S := by
          rw [image_image]
          exact image_congr (show EqOn (c.symm ∘ c) id S from fun _ hx => c.left_inv (hs hx)) |>.trans (image_id S)
        rw [← he]
        exact (HereditarilyLindelofSpace.isLindelof _).image_of_continuousOn
          (c.continuousOn_symm.mono (image_subset_iff.mpr fun _ hx => c.map_source (hs hx)))
      choose f hf hp hs he using fun x : S => localBump S (hw.inter (vo i)) x x.property
      obtain ⟨u, hu'⟩ := hl.indexed_countable_subcover (fun x : S => interior {y | f x y = 1})
        (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (he ⟨x,hx⟩)⟩)
      refine ⟨f ∘ u, fun n => hf (u n), fun n => hp (u n), fun n => hs (u n), fun x hx => ?_⟩
      obtain ⟨n, hn'⟩ := mem_iUnion.mp (hu' hx)
      exact ⟨n, mem_interior_iff_mem_nhds.mp hn'⟩
    choose g hg hp hs he using charts
    have lf (n : ℕ) : LocallyFinite (fun i => support (g i n)) :=
      vf.subset fun i => (hs i n).trans inter_subset_right
    refine ⟨fun n x => Real.smoothTransition (∑ᶠ i, g i n x), fun n =>
      Real.smoothTransition.contDiff.contMDiff.comp (contMDiff_finsum (fun i => hg i n) (lf n)), ?_, ?_⟩
    · intro n x hx
      change Real.smoothTransition (∑ᶠ i, g i n x) = 0
      rw [finsum_eq_zero_of_forall_eq_zero (fun i => show g i n x = 0 from
        notMem_support.mp fun h => hx (hs i n h).1), Real.smoothTransition.zero]
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (vc.symm ▸ mem_univ x : x ∈ ⋃ i, V i)
      obtain ⟨n, hn'⟩ := he i x ⟨hx,hi⟩
      refine ⟨n, ?_⟩
      filter_upwards [hn'] with y hy
      exact Real.smoothTransition.one_of_one_le ((show g i n y = 1 from hy).symm.le.trans
        (single_le_finsum i ((lf n).point_finite y) fun j => hp j n y))
  have sep (s t : Set M) (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
      ∃ f : C(M, ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧ EqOn f 0 s ∧ EqOn f 1 t ∧
        ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨a, ha, az, ae⟩ := layers _ hs.isOpen_compl
    obtain ⟨b, hb, bz, be⟩ := layers _ ht.isOpen_compl
    let r := fun n x => (1 - a n x) * (1 - b n x)
    let p := fun (n : ℕ) (x : M) => ∏ j ∈ Finset.range n, r j x
    let q := fun n x => p n x * a n x
    have hr (n) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (r n) :=
      (contMDiff_const.sub (ha n)).mul (contMDiff_const.sub (hb n))
    have hq (n) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (q n) :=
      (contMDiff_finsetProd (f := r) (t := Finset.range n) (fun j _ => hr j)).mul (ha n)
    have stop (x : M) : ∃ n, ∀ᶠ y in 𝓝 x, r n y = 0 := by
      by_cases h : x ∈ s
      · obtain ⟨n, hn'⟩ := be x (disjoint_left.mp hd h)
        refine ⟨n, ?_⟩
        filter_upwards [hn'] with y hy
        simp [r, show b n y = 1 from hy]
      · obtain ⟨n, hn'⟩ := ae x h
        refine ⟨n, ?_⟩
        filter_upwards [hn'] with y hy
        simp [r, show a n y = 1 from hy]
    have halt (x : M) (n : ℕ) (h : r n x = 0) (m : ℕ) (hm : n < m) : q m x = 0 := by
      have hh : p m x = 0 := Finset.prod_eq_zero (Finset.mem_range.mpr hm) h
      exact mul_eq_zero_of_left hh _
    have lf : LocallyFinite (fun n => support (q n)) := by
      intro x
      obtain ⟨n, h⟩ := stop x
      refine ⟨{y | r n y = 0}, h, (finite_Iic n).subset ?_⟩
      rintro m ⟨y, hy, hy'⟩
      exact le_of_not_gt fun hlt => hy (halt y n hy' m hlt)
    have hf := Real.smoothTransition.contDiff.contMDiff.comp (contMDiff_finsum hq lf)
    refine ⟨⟨_, hf.continuous⟩, hf, ?_, ?_, fun _ =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
    · intro x hx
      change Real.smoothTransition (∑ᶠ n, q n x) = 0
      rw [finsum_eq_zero_of_forall_eq_zero (fun n => show q n x = 0 from
        mul_eq_zero_of_right _ (az n x (not_not.mpr hx))), Real.smoothTransition.zero]
    · intro x hx
      change Real.smoothTransition (∑ᶠ n, q n x) = 1
      obtain ⟨n, hn'⟩ := stop x
      have hz := hn'.self_of_nhds
      have tel (m : ℕ) : (∑ j ∈ Finset.range m, q j x) = 1 - p m x := by
        induction m with
        | zero => simp [p]
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, show p (m+1) x = p m x * r m x from Finset.prod_range_succ _ _]
          simp only [q, r, bz m x (not_not.mpr hx)]
          ring
      have sub : support (fun m => q m x) ⊆ (Finset.range (n+1) : Set ℕ) :=
        fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt fun h => hm (halt x n hz m h)))
      have hp : p (n+1) x = 0 := Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self n)) hz
      rw [finsum_eq_sum_of_support_subset _ sub, tel, hp, sub_zero, Real.smoothTransition.one]
  obtain ⟨f, hf, hsub⟩ := BumpCovering.exists_isSubordinate_of_prop
    (ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞) sep isClosed_univ U ho (by rw [hu])
  exact ⟨f.toSmoothPartitionOfUnity hf, hsub.toSmoothPartitionOfUnity hf⟩
