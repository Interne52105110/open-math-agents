import OMAStatements.S_mo_319074
import Mathlib

/-!
Use binary digits in base sixteen to build a grid. Thin each perfect set
so it either meets each row in at most one point or meets at most one row,
even after translation or reflection. A relation with small fibers lets us
choose two summands for each real while leaving each thinned set almost empty.
-/

open OMA.S_mo_319074 Set Cardinal Function Filter Topology CantorScheme Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_319074.main := by
  classical
  let T := ℕ → Bool
  have ct : #T = 𝔠 := by simp [T]
  have unc : ¬ (Set.univ : Set T).Countable := by
    intro h
    have := Cardinal.mk_le_aleph0_iff.mpr h.to_subtype
    rw [mk_univ, ct] at this
    exact aleph0_lt_continuum.not_ge this
  have extract (g : T → ℝ) (gc : Continuous g) (gi : Injective g) :
      ∃ Q, PerfectSet Q ∧ Q ⊆ range g := by
    obtain ⟨Q,h,n,s⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
      (isCompact_range gc).isClosed (fun hc => unc (by simpa using hc.preimage gi))
    exact ⟨Q,⟨h,n⟩,s⟩
  let B (a : T) := Real.ofDigits (fun n => if a n then (1 : Fin 16) else 0)
  have bc : Continuous B := by
    apply Real.continuous_ofDigits.comp
    exact continuous_pi fun i => (continuous_of_discreteTopology
      (f := fun b : Bool => if b then (1 : Fin 16) else 0)).comp (continuous_apply i)
  let sh (a : T) : T := fun i => a (i+1)
  let bit (a : T) : ℕ := if a 0 then 1 else 0
  have step (a : T) : 16 * B a = (bit a : ℝ) + B (sh a) := by
    unfold B
    rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
    simp [Real.ofDigitsTerm, bit, sh, apply_ite]
    split <;> ring
  have bd (a : T) : 0 ≤ B a ∧ B a ≤ 1/8 := by
    refine ⟨Real.ofDigits_nonneg _, ?_⟩
    have h : B (sh a) ≤ 1 := Real.ofDigits_le_one _
    have hb : (bit a : ℝ) ≤ 1 := by unfold bit; split <;> norm_num
    linarith [step a]
  let F (a b c d : T) := 4 * B a + B b + B c + B d
  let N (a b c d : T) := 4 * bit a + bit b + bit c + bit d
  have decomp (a b c d : T) :
      16 * F a b c d = (N a b c d : ℝ) + F (sh a) (sh b) (sh c) (sh d) := by
    unfold F N
    push_cast
    linarith only [step a, step b, step c, step d]
  have fl (a b c d : T) : ⌊16 * F a b c d⌋₊ = N a b c d := by
    rw [decomp]
    have hn : 0 ≤ F (sh a) (sh b) (sh c) (sh d) := by
      unfold F
      linarith only [(bd (sh a)).1, (bd (sh b)).1, (bd (sh c)).1, (bd (sh d)).1]
    apply (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hn)).mpr
    refine ⟨le_add_of_nonneg_right hn, ?_⟩
    gcongr
    unfold F
    linarith only [(bd (sh a)).2, (bd (sh b)).2, (bd (sh c)).2, (bd (sh d)).2]
  have sep (a b c d e f g j : T) (h : F a b c d = F e f g j) : a = e := by
    funext n
    induction n generalizing a b c d e f g j
    all_goals
      have hn : N a b c d = N e f g j := by rw [← fl, ← fl e, h]
    case zero =>
        have hb (x : T) : bit x ≤ 1 := by unfold bit; split <;> decide
        have h0 : bit a = bit e := by
          unfold N at hn
          have := hb b
          have := hb c
          have := hb d
          have := hb f
          have := hb g
          have := hb j
          omega
        unfold bit at h0
        cases ha : a 0 <;> cases he : e 0 <;> simp [ha, he] at h0 ⊢
    case succ n ih =>
        refine ih (sh a) (sh b) (sh c) (sh d) (sh e) (sh f) (sh g) (sh j) ?_
        exact add_left_cancel ((decomp a b c d).symm.trans (by rw [h, decomp e, hn]))
  have bi : Injective B := by
    intro a b h
    exact sep a a a a b a a a (by unfold F; rw [h])
  let D := range (fun p : T × T => B p.1 - B p.2)
  have dc : IsClosed D := (isCompact_range
    ((bc.comp continuous_fst).sub (bc.comp continuous_snd))).isClosed
  have ds {x y : ℝ} (h : x-y ∈ D) : y-x ∈ D := by
    obtain ⟨⟨a,b⟩,he⟩ := h
    exact ⟨(b,a), by change B b - B a = _; change B a - B b = _ at he; linarith⟩
  let good (Q : Set ℝ) :=
    (∀ x ∈ Q, ∀ y ∈ Q, x-y ∈ D) ∨ (∀ x ∈ Q, ∀ y ∈ Q, x-y ∈ D → x = y)
  have thin (P : Set ℝ) (hp : PerfectSet P) :
      ∃ Q, PerfectSet Q ∧ Q ⊆ P ∧ good Q := by
    by_cases h : ∃ Q, PerfectSet Q ∧ Q ⊆ P ∧ ∀ x ∈ Q, ∀ y ∈ Q, x-y ∈ D
    · obtain ⟨Q,hq,s,r⟩ := h
      exact ⟨Q,hq,s,.inl r⟩
    let W := {Q : Set ℝ // PerfectSet Q ∧ Q ⊆ P}
    have splitW (q : W) (ε : ENNReal) (he : 0 < ε) :
        ∃ f : Bool → W, (∀ a, (f a).val ⊆ q.val ∧ Metric.ediam (f a).val ≤ ε) ∧
          ∀ a b, a ≠ b → ∀ x ∈ (f a).val, ∀ y ∈ (f b).val, x-y ∉ D := by
      have hn : ¬ ∀ x ∈ q.val, ∀ y ∈ q.val, x-y ∈ D :=
        fun e => h ⟨_,q.property.1,q.property.2,e⟩
      push Not at hn
      obtain ⟨x,hx,y,hy,hd⟩ := hn
      obtain ⟨u,hu,v,hv,hs⟩ := mem_nhds_prod_iff.mp
        ((dc.isOpen_compl.preimage (continuous_fst.sub continuous_snd)).mem_nhds
          (show (x,y) ∈ (fun p : ℝ × ℝ => p.1-p.2) ⁻¹' Dᶜ from hd))
      have shrink (z : ℝ) (hz : z ∈ q.val) (s : Set ℝ) (hs : s ∈ 𝓝 z) :
          ∃ r : W, r.val ⊆ q.val ∧ Metric.ediam r.val ≤ ε ∧ r.val ⊆ s := by
        obtain ⟨t,ht,tc,ts⟩ := exists_mem_nhds_isClosed_subset hs
        obtain ⟨p,n⟩ := q.property.1.1.closure_nhds_inter z hz
          (mem_interior_iff_mem_nhds.mpr ht) isOpen_interior
        obtain ⟨r,_,⟨pr,nr,sr,dr⟩,_⟩ := p.small_diam_splitting n he
        have sq := sr.trans (closure_minimal inter_subset_right q.property.1.1.closed)
        exact ⟨⟨r,⟨pr,nr⟩,sq.trans q.property.2⟩,sq,dr,
          sr.trans ((closure_minimal (inter_subset_left.trans interior_subset) tc).trans ts)⟩
      obtain ⟨r,sr,dr,ur⟩ := shrink x hx u hu
      obtain ⟨s,ss,ds',vs⟩ := shrink y hy v hv
      refine ⟨fun b => if b then s else r, ?_, ?_⟩
      · rintro (_|_)
        · exact ⟨sr,dr⟩
        · exact ⟨ss,ds'⟩
      rintro (_|_) (_|_) hab a ha b hb hab' <;> try contradiction
      · exact hs (show (a,b) ∈ u ×ˢ v from ⟨ur ha, vs hb⟩) hab'
      exact hs (show (b,a) ∈ u ×ˢ v from ⟨ur hb, vs ha⟩) (ds hab')
    obtain ⟨u, -, up, hu⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ENNReal)
    choose f hf hf' using fun q n => splitW q (u n) (up n).1
    let w : List Bool → W := List.rec ⟨P,hp,Subset.rfl⟩ fun a l r => f r (l.length+1) a
    let A (l : List Bool) := (w l).val
    have ha : ClosureAntitone A := by
      apply CantorScheme.Antitone.closureAntitone _ (fun l => (w l).property.1.1.closed)
      exact fun l a => (hf (w l) (l.length+1) a).1
    have hv : VanishingDiam A := by
      intro x
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      · simp
      rw [eventually_atTop]
      refine ⟨1, fun m hm => ?_⟩
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      convert! (hf (w (PiNat.res x n)) ((PiNat.res x n).length+1) (x n)).2 using 1
      rw [PiNat.res_length]
    have dom (x : T) : x ∈ (inducedMap A).1 := by
      rw [ha.map_of_vanishingDiam hv fun l => (w l).property.1.2]
      exact mem_univ _
    let g (x : T) := (inducedMap A).2 ⟨x,dom x⟩
    have uniq (x y : T) (he : g x - g y ∈ D) : x = y := by
      apply PiNat.res_injective
      funext n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [PiNat.res_succ, PiNat.res_succ, ih]
        congr 1
        by_contra hn
        have mx : g x ∈ A (x n :: PiNat.res x n) := map_mem ⟨x,dom x⟩ (n+1)
        rw [ih] at mx
        exact hf' (w (PiNat.res y n)) ((PiNat.res y n).length+1) _ _ hn _ mx _
          (map_mem ⟨y,dom y⟩ (n+1)) he
    have gi : Injective g := fun x y e => uniq x y ⟨(x,x),by simp [e]⟩
    have gc : Continuous g := hv.map_continuous.comp (by fun_prop :
      Continuous (fun x : T => (⟨x,dom x⟩ : (inducedMap A).1)))
    obtain ⟨Q,hq,sq⟩ := extract g gc gi
    refine ⟨Q,hq,sq.trans ?_,.inr ?_⟩
    · rintro _ ⟨x,rfl⟩
      exact (w (PiNat.res x 0)).property.2 (map_mem ⟨x,dom x⟩ 0)
    intro a ha' b hb' hd
    obtain ⟨x,rfl⟩ := sq ha'
    obtain ⟨y,rfl⟩ := sq hb'
    exact congrArg g (uniq x y hd)
  have avoid {I : Type} (small : #I < #ℝ) (bad : I → T → Prop)
      (unique : ∀ i x y, bad i x → bad i y → x = y) : ∃ x, ∀ i, ¬ bad i x := by
    by_contra! h
    choose i hi using h
    have inj : Injective i := by
      intro x y he
      exact unique (i y) x y (he ▸ hi x) (hi y)
    have hle := mk_le_of_injective inj
    rw [ct, ← mk_real] at hle
    exact small.not_ge hle
  have twice {I : Type} (h : #I < #ℝ) : #(I × Bool) < #ℝ := by
    rw [mk_prod, lift_id, lift_id, mk_bool]
    exact Cardinal.mul_lt_of_lt (aleph0_le_mk _) h
      (lt_of_lt_of_le (by simp : (2 : Cardinal) < ℵ₀) (aleph0_le_mk _))
  have card : #ℝ = #(ℕ → ℝ) := by
    rw [mk_arrow, lift_id, lift_id, mk_nat, mk_real, continuum_power_aleph0]
  obtain ⟨enum⟩ := Cardinal.eq.mp card
  let P (i : ℝ) := closure (range (enum i))
  have cover (p : Set ℝ) (h : PerfectSet p) : ∃ i, P i = p := by
    let _ : Nonempty p := h.2.to_subtype
    obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq p
    obtain ⟨i,hi⟩ := enum.surjective (Subtype.val ∘ s)
    refine ⟨i,?_⟩
    unfold P
    rw [hi, Set.range_comp]
    apply Subset.antisymm
    · exact closure_minimal (by rintro _ ⟨z,_,rfl⟩; exact z.property) h.1.closed
    intro x hx
    exact image_closure_subset_closure_image continuous_subtype_val
      ⟨⟨x,hx⟩,hs ⟨x,hx⟩,rfl⟩
  have pick (i : ℝ) : ∃ q, good q ∧ (PerfectSet (P i) → PerfectSet q ∧ q ⊆ P i) := by
    by_cases h : PerfectSet (P i)
    · obtain ⟨q,hq,s,t⟩ := thin _ h
      exact ⟨q,t,fun _ => ⟨hq,s⟩⟩
    exact ⟨∅,.inl (by simp),fun e => (h e).elim⟩
  choose Q hQ subQ using pick
  obtain ⟨r,hr,hr'⟩ := exists_rel_mk_fibers_lt ℝ
  let L (i : ℝ) := ∀ x ∈ Q i, ∀ y ∈ Q i, x-y ∈ D
  let H (z : ℝ) (t : Bool) (a b : T) :=
    if t then z - (4 * B a + B b) else 4 * B a + B b
  have choosePair (z : ℝ) :
      ∃ a b, ∀ i, r i z → ∀ t, H z t a b ∉ Q i := by
    let I := {i // r i z} × Bool
    have sm : #I < #ℝ := twice (hr' z)
    have row : ∃ a, ∀ i : I, ¬ (L i.1.val ∧ ∃ b, H z i.2 a b ∈ Q i.1.val) := by
      apply avoid sm (fun i a => L i.1.val ∧ ∃ b, H z i.2 a b ∈ Q i.1.val)
      rintro ⟨⟨i,hi⟩,t⟩ a e ⟨hl,b,hb⟩ ⟨_,f,hf⟩
      have hd : (4 * B a + B b) - (4 * B e + B f) ∈ D := by
        cases t
        · exact hl _ hb _ hf
        have h := hl _ hf _ hb
        change (z - (4 * B e + B f)) - (z - (4 * B a + B b)) ∈ D at h
        rw [show z - (4 * B e + B f) - (z - (4 * B a + B b)) =
          4 * B a + B b - (4 * B e + B f) by ring] at h
        exact h
      obtain ⟨⟨c,d⟩,hc⟩ := hd
      change B c - B d = _ at hc
      apply sep a b d a e f c a
      unfold F
      linarith only [hc]
    obtain ⟨a,ha⟩ := row
    have col : ∃ b, ∀ i : I, H z i.2 a b ∉ Q i.1.val := by
      apply avoid sm (fun i b => H z i.2 a b ∈ Q i.1.val)
      rintro ⟨⟨i,hi⟩,t⟩ b f hb hf
      rcases hQ i with hl|hl
      · exact (ha (⟨i,hi⟩,t) ⟨hl,b,hb⟩).elim
      have he : H z t a b = H z t a f := by
        apply hl _ hb _ hf
        cases t
        · exact ⟨(b,f), by change B b - B f = 4 * B a + B b - (4 * B a + B f); ring⟩
        exact ⟨(f,b), by change B f - B b = z - (4 * B a + B b) - (z - (4 * B a + B f)); ring⟩
      apply bi
      cases t <;> simpa [H] using he
    obtain ⟨b,hb⟩ := col
    exact ⟨a,b,fun i hi t => hb (⟨i,hi⟩,t)⟩
  choose a b hab using choosePair
  let v (z : ℝ) (t : Bool) := H z t (a z) (b z)
  let A := range (fun p : ℝ × Bool => v p.1 p.2)
  refine ⟨A,?_,Set.eq_univ_iff_forall.mpr fun z => ?_⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := cover p hp
    obtain ⟨hq,sq⟩ := subQ i hp
    obtain ⟨g,sg,cg,ig⟩ := hq.1.exists_nat_bool_injection hq.2
    let E := cantorSpaceHomeomorphNatToCantorSpace.symm
    let k (x y : T) := g (E (fun n => if n = 0 then x else y))
    have pair (x y w u : T) (h : k x y = k w u) : x = w ∧ y = u := by
      have he : (fun n : ℕ => if n = 0 then x else y) =
          (fun n => if n = 0 then w else u) := E.injective (ig h)
      exact ⟨by simpa using congrFun he 0, by simpa using congrFun he 1⟩
    let J := {z // ¬ r i z} × Bool
    obtain ⟨x,hx⟩ := avoid (twice (hr i)) (fun (j : J) x => ∃ y, k x y = v j.1.val j.2)
      (by
        rintro j x w ⟨y,hy⟩ ⟨u,hu⟩
        exact (pair x y w u (hy.trans hu.symm)).1)
    have ck : Continuous (k x) := by
      apply cg.comp
      apply E.continuous.comp
      apply continuous_pi
      intro n
      by_cases hn : n = 0
      · simp [hn]
        exact continuous_const
      simp [hn]
      exact continuous_id
    obtain ⟨q,hq',s⟩ := extract (k x) ck (fun y u h => (pair x y x u h).2)
    have ss : q ⊆ Q i := s.trans (range_subset_iff.mpr fun y => sg ⟨E (fun n => if n = 0 then x else y),rfl⟩)
    refine ⟨q,ss.trans sq,hq',Set.disjoint_left.mpr ?_⟩
    rintro _ hy ⟨⟨z,t⟩,rfl⟩
    exact hx (⟨z,fun h => hab z i h t (ss hy)⟩,t) (s hy)
  exact Set.mem_add.mpr ⟨v z false,⟨(z,false),rfl⟩,v z true,⟨(z,true),rfl⟩,by simp [v,H]⟩
