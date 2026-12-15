import OMAStatements.S_mo_255793
import Mathlib

/-!
Refine each cover with a finite net for the compact part. For separated
sequences pass to a subsequence on which the compact part is Cauchy.
Failure of total boundedness gives a sequence witnessing positivity for
all three measures.
-/

open OMA.S_mo_255793 Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_255793.main := by
  classical
  intro E F _ _ _ _ _ T φ
  have dn {X : Type} [MetricSpace X] {s : Set X} (hs : Bornology.IsBounded s) :
      {r | 0 ≤ r ∧ DiameterCover s r}.Nonempty :=
    ⟨diam s, diam_nonneg, {s}, finite_singleton _, fun x hx => ⟨s,rfl,hx⟩,
      by rintro A (rfl : A = s) x hx y hy; exact dist_le_diam_of_mem hs hx hy⟩
  have bn {X : Type} [NormedAddCommGroup X] {s : Set X} (hs : Bornology.IsBounded s) :
      {r | 0 ≤ r ∧ BallCover s r}.Nonempty := by
    obtain ⟨r,hr,h⟩ := hs.subset_closedBall_lt 0 0
    exact ⟨r,hr.le,{0},finite_singleton _,fun x hx => ⟨0,rfl,h hx⟩⟩
  have sb {X : Type} [MetricSpace X] {s : Set X} (hs : Bornology.IsBounded s) :
      BddAbove ({0} ∪ {r | 0 ≤ r ∧ Separated s r}) := by
    refine ⟨diam s, ?_⟩
    rintro r (h | ⟨_,f,hf,hd⟩)
    · exact (show r = 0 from h).le.trans diam_nonneg
    · exact (hd 0 1 zero_ne_one).le.trans (dist_le_diam_of_mem hs (hf 0) (hf 1))
  have pos {X : Type} [NormedAddCommGroup X] {s : Set X}
      (hs : Bornology.IsBounded s) (ht : ¬ TotallyBounded s) : 0 < measure φ s := by
    rw [Metric.totallyBounded_iff] at ht
    push Not at ht
    obtain ⟨r,hr,h⟩ := ht
    have step : ∀ t : Finset X, (∀ x ∈ t, x ∈ s) →
        ∃ y ∈ s, ∀ x ∈ t, r ≤ dist x y := by
      intro t _
      by_contra! hn
      apply h t t.finite_toSet
      intro y hy
      obtain ⟨x,hx,hxy⟩ := hn y hy
      exact mem_iUnion₂.mpr ⟨x,hx,mem_ball.mpr ((dist_comm y x).trans_lt hxy)⟩
    obtain ⟨f,hf,hd⟩ := exists_seq_of_forall_finset_exists (· ∈ s)
      (fun x y => r ≤ dist x y) step
    have sep : ∀ i j, i ≠ j → r ≤ dist (f i) (f j) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hd i j hlt
      · rw [dist_comm]; exact hd j i hlt
    have repeatVal {Y : Type} {C : Set Y} (hc : C.Finite) (g : ℕ → Y)
        (hg : ∀ i, g i ∈ C) : ∃ i j, i ≠ j ∧ g i = g j := by
      obtain ⟨i,_,j,_,hij,he⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo
        (f := g) (fun i _ => hg i) hc
      exact ⟨i,j,hij,he⟩
    cases φ with
    | kuratowski =>
      refine hr.trans_le (le_csInf (dn hs) ?_)
      rintro b ⟨_,C,hc,hcover,hdiam⟩
      choose g hg hm using fun i => hcover _ (hf i)
      obtain ⟨i,j,hij,he⟩ := repeatVal hc g hg
      exact (sep i j hij).trans (hdiam _ (hg i) _ (hm i) _ (he.symm ▸ hm j))
    | hausdorff =>
      refine (half_pos hr).trans_le (le_csInf (bn hs) ?_)
      rintro b ⟨_,C,hc,hcover⟩
      choose g hg hm using fun i => hcover _ (hf i)
      obtain ⟨i,j,hij,he⟩ := repeatVal hc g hg
      have hi := hm i
      rw [he] at hi
      linarith [sep i j hij, dist_triangle_right (f i) (f j) (g j), hm j]
    | istratescu =>
      exact (half_pos hr).trans_le (le_csSup (sb hs)
        (Or.inr ⟨(half_pos hr).le,f,hf,fun i j hij => (half_lt_self hr).trans_le (sep i j hij)⟩))
  have adm {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      (U K : D →L[ℝ] F) (hc : IsCompactOperator K) (k : ℝ) (hk : ‖U - K‖ < k) :
      Admissible φ U k := by
    have kp := lt_of_le_of_lt (norm_nonneg _) hk
    refine ⟨kp, ?_⟩
    intro s hs
    have compact := hc.isCompact_closure_image_of_bounded (f := K.toLinearMap) hs
    have net (δ : ℝ) (hδ : 0 < δ) :
        ∃ B : Set F, B.Finite ∧ ∀ x ∈ s, ∃ z ∈ B, dist (K x) z ≤ δ := by
      obtain ⟨B,hB,h⟩ := Metric.totallyBounded_iff.mp compact.totallyBounded δ hδ
      refine ⟨B,hB,fun x hx => ?_⟩
      obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (h (subset_closure (mem_image_of_mem _ hx)))
      exact ⟨z,hz,(mem_ball.mp hxz).le⟩
    have est (x y : D) (z w : F) :
        dist ((U-K) x + z) ((U-K) y + w) ≤ k * dist x y + dist z w :=
      (dist_add_add_le _ _ _ _).trans (add_le_add ((U-K).dist_le_opNorm x y |>.trans
        (mul_le_mul_of_nonneg_right hk.le dist_nonneg)) le_rfl)
    have de (x : D) : (U-K) x + K x = U x := sub_add_cancel _ _
    have bound (x y : D) : dist (U x) (U y) ≤ k * dist x y + dist (K x) (K y) := by
      simpa only [de] using est x y (K x) (K y)
    cases φ with
    | kuratowski =>
      rw [mul_comm, ← div_le_iff₀ kp]
      refine le_csInf (dn hs) ?_
      rintro r ⟨hr,C,hC,hcov,hdiam⟩
      rw [div_le_iff₀ kp, mul_comm]
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨B,hB,hnet⟩ := net _ (half_pos hε)
      let A : Set D × F → Set F := fun p => U '' (p.1 ∩ K ⁻¹' closedBall p.2 (ε/2))
      refine csInf_le ⟨0,fun _ h => h.1⟩ ⟨by positivity,A '' (C ×ˢ B),
        (hC.prod hB).image _,?_,?_⟩
      · rintro _ ⟨x,hx,rfl⟩
        obtain ⟨c,hc',hxc⟩ := hcov x hx
        obtain ⟨b,hb,hxb⟩ := hnet x hx
        exact ⟨_,⟨(c,b),⟨hc',hb⟩,rfl⟩,x,⟨hxc,hxb⟩,rfl⟩
      · rintro _ ⟨⟨c,b⟩,⟨hc',_⟩,rfl⟩ _ ⟨x,⟨hx,hxb⟩,rfl⟩ _ ⟨y,⟨hy,hyb⟩,rfl⟩
        refine (bound x y).trans (add_le_add (mul_le_mul_of_nonneg_left
          (hdiam c hc' x hx y hy) kp.le) ?_)
        change dist (K x) b ≤ ε/2 at hxb
        change dist (K y) b ≤ ε/2 at hyb
        linarith [dist_triangle_right (K x) (K y) b]
    | hausdorff =>
      rw [mul_comm, ← div_le_iff₀ kp]
      refine le_csInf (bn hs) ?_
      rintro r ⟨hr,C,hC,hcov⟩
      rw [div_le_iff₀ kp, mul_comm]
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨B,hB,hnet⟩ := net ε hε
      let g : D × F → F := fun p => (U-K) p.1 + p.2
      refine csInf_le ⟨0,fun _ h => h.1⟩ ⟨by positivity,g '' (C ×ˢ B),
        (hC.prod hB).image _,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨c,hc',hxc⟩ := hcov x hx
      obtain ⟨b,hb,hxb⟩ := hnet x hx
      refine ⟨_,⟨(c,b),⟨hc',hb⟩,rfl⟩,?_⟩
      rw [← de x]
      exact (est x c (K x) b).trans (add_le_add (mul_le_mul_of_nonneg_left hxc kp.le) hxb)
    | istratescu =>
      let m := measure MeasureKind.istratescu s
      have hm : 0 ≤ m := le_csSup (sb hs) (Or.inl rfl)
      refine csSup_le ⟨0,Or.inl rfl⟩ ?_
      rintro r (h | ⟨_,f,hf,hd⟩)
      · exact (show r = 0 from h).le.trans (mul_nonneg kp.le hm)
      choose x hx he using hf
      obtain ⟨_,_,a,ha,ht⟩ := compact.tendsto_subseq
        (x := fun i => K (x i)) (fun i => subset_closure (mem_image_of_mem _ (hx i)))
      change r ≤ k * m
      by_contra! h
      obtain ⟨b,hb,hbr⟩ := exists_between ((lt_div_iff₀' kp).mpr h)
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (r - k*b)
        (sub_pos.mpr ((lt_div_iff₀' kp).mp hbr))
      apply hb.not_ge
      refine le_csSup (sb hs) (Or.inr ⟨(hm.trans hb.le),fun i => x (a (N+i)),
        fun i => hx _,?_⟩)
      intro i j hij
      have hsep := hd (a (N+i)) (a (N+j)) (ha.injective.ne (by omega))
      rw [← he, ← he] at hsep
      have hsmall : dist (K (x (a (N+i)))) (K (x (a (N+j)))) < r - k*b :=
        hN (N+i) (by omega) (N+j) (by omega)
      apply lt_of_mul_lt_mul_left _ kp.le
      linarith [bound (x (a (N+i))) (x (a (N+j)))]
  have upper {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      (U K : D →L[ℝ] F) (hc : IsCompactOperator K) : coefficient φ U ≤ ‖U-K‖ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    exact csInf_le ⟨0,fun _ h => h.1.le⟩ (adm U K hc _ (lt_add_of_pos_right _ hε))
  have ne : {r | ∃ K : E →L[ℝ] F, IsCompactOperator K ∧ r = ‖T-K‖}.Nonempty :=
    ⟨_,0,isCompactOperator_zero,rfl⟩
  have ae : {k | Admissible φ T k}.Nonempty :=
    ⟨_,adm T 0 isCompactOperator_zero _ (lt_add_of_pos_right _ zero_lt_one)⟩
  have nn : 0 ≤ coefficient φ T := le_csInf ae fun _ h => h.1.le
  have en : 0 ≤ essentialNorm T := by
    refine le_csInf ne ?_
    rintro _ ⟨_,_,rfl⟩
    exact norm_nonneg _
  refine ⟨nn,le_csInf ne ?_,csInf_le ⟨0,?_⟩ ⟨0,isCompactOperator_zero,by rw [sub_zero]⟩,
    ⟨fun hp hc => hp.not_ge (by simpa using upper T T hc),?_⟩,?_⟩
  · rintro _ ⟨K,hK,rfl⟩
    exact upper T K hK
  · rintro _ ⟨_,_,rfl⟩
    exact norm_nonneg _
  · intro hn
    let s := ball (0 : E) 1
    have hs : Bornology.IsBounded s := isBounded_ball
    have ht : ¬ TotallyBounded (T '' s) := fun h =>
      hn ((isCompactOperator_iff_isCompact_closure_image_ball T.toLinearMap zero_lt_one).mpr
        (h.closure.isCompact_of_isClosed isClosed_closure))
    have hp := pos (T.lipschitz.isBounded_image hs) ht
    let b := |measure φ s| + 1
    have hb : 0 < b := by unfold b; positivity
    refine (div_pos hp hb).trans_le (le_csInf ae ?_)
    intro k hk
    rw [div_le_iff₀ hb]
    exact (hk.2 s hs).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hk.1.le)
  · intro D _ _ S
    have comp (K : E →L[ℝ] F) (hK : IsCompactOperator K) :
        coefficient φ (T.comp S) ≤ ‖T-K‖ * ‖S‖ := by
      refine (upper _ (K.comp S) (hK.comp_clm S)).trans ?_
      rw [← ContinuousLinearMap.sub_comp]
      exact (T-K).opNorm_comp_le S
    rcases (norm_nonneg S).eq_or_lt with h | h
    · simpa [← h] using comp 0 isCompactOperator_zero
    rw [← div_le_iff₀ h]
    refine le_csInf ne ?_
    rintro _ ⟨K,hK,rfl⟩
    exact (div_le_iff₀ h).mpr (comp K hK)
