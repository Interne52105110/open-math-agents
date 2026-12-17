import OMAStatements.S_mo_506346
import Mathlib

/-!
The coordinate change is a difference of prefix sums. Common terms
cancel, and every remaining gap is finite on the overlap. This gives
both openness of the overlap and continuity of the coordinate change.
-/

open OMA.S_mo_506346 Topology Filter in
open scoped ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_506346.main := by
  have eqChart {n : ℕ} (i j : Fin (n+1)) (b c : Base n) (x y : ℝ) (u v : Circle) :
      chart i (b,x,u) = chart j (c,y,v) ↔
      b = c ∧ cuts b i = cuts b j ∧ y = x + (gapSum b j - gapSum b i) ∧ u = v := by
    unfold chart
    rw [Quotient.eq]
    change chartKey (n := n) ⟨i,b,x,u⟩ = chartKey (n := n) ⟨j,c,y,v⟩ ↔ _
    simp only [chartKey, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,h,e,rfl⟩
      exact ⟨rfl,h,by linarith,rfl⟩
    · rintro ⟨rfl,h,rfl,rfl⟩
      exact ⟨rfl,h,by ring,rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have h : ∀ a b : Cylinder, zeroSetoid.r a b → a.2 = b.2 := by
      rintro a b ⟨_,_,e⟩
      exact e
    refine ⟨{ toFun := Quotient.lift Prod.snd h
              invFun := fun u => Quotient.mk zeroSetoid (0,u)
              left_inv := ?_
              right_inv := fun _ => rfl
              continuous_toFun := continuous_snd.quotient_lift h
              continuous_invFun := continuous_quotient_mk'.comp
                (continuous_const.prodMk continuous_id) }, fun _ => rfl⟩
    intro z
    induction z using Quotient.inductionOn with
    | _ p => exact Quotient.sound ⟨p.1,zero_add _,rfl⟩
  · have h : ∀ a b : Charts 0, (chartSetoid 0).r a b → a.2.2 = b.2.2 := by
      rintro ⟨i,b,x,u⟩ ⟨j,c,y,v⟩ e
      obtain ⟨rfl,_,rfl,rfl⟩ := (eqChart i j b c x y u v).mp (Quotient.sound e)
      rw [show i = j by omega, sub_self, add_zero]
    refine ⟨{ toFun := fun p => chart 0 ((fun k => Fin.elim0 k), p)
              invFun := Quotient.lift (fun a => a.2.2) h
              left_inv := fun _ => rfl
              right_inv := ?_
              continuous_toFun := continuous_quotient_mk'.comp (continuous_sigmaMk.comp
                (continuous_const.prodMk continuous_id))
              continuous_invFun := (continuous_sigma (fun _ => continuous_snd)).quotient_lift h },
            fun _ => rfl⟩
    intro z
    induction z using Quotient.inductionOn with
    | _ a =>
      obtain ⟨i,b,p⟩ := a
      rw [show i = 0 by omega, Subsingleton.elim b (fun k => Fin.elim0 k)]
      rfl
  intro n
  refine ⟨?_, ?_, ?_, eqChart, ?_⟩
  · rw [(isQuotientMap_quotient_mk' (s := chartSetoid n)).continuous_iff]
    exact continuous_sigma (fun _ => continuous_fst)
  · intro i
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact continuous_quotient_mk'.comp continuous_sigmaMk
    · rintro ⟨b,x,u⟩ ⟨c,y,v⟩ h
      obtain ⟨rfl,_,rfl,rfl⟩ := (eqChart i i b c x y u v).mp h
      simp
    intro s hs
    rw [← (isQuotientMap_quotient_mk' (s := chartSetoid n)).isOpen_preimage, isOpen_sigma_iff]
    intro j
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨b,x,u⟩ ⟨⟨c,y,v⟩,hp,he⟩
    obtain ⟨eb,hc,ey,ev⟩ := (eqChart j i b c x y u v).mp he.symm
    subst c y v
    have same (k : Fin n) (hk : b k = ⊤) : k.castSucc < j ↔ k.castSucc < i := by
      simpa [cuts,hk] using Set.ext_iff.mp hc k
    have near : ∀ᶠ p : Chart n in 𝓝 (b,x,u), cuts p.1 j = cuts p.1 i := by
      have ha : ∀ᶠ p : Chart n in 𝓝 (b,x,u), ∀ k, p.1 k = ⊤ → b k = ⊤ := by
        apply eventually_all.mpr
        intro k
        by_cases h : b k = ⊤
        · exact Eventually.of_forall fun _ _ => h
        have h' : Continuous (fun p : Chart n => p.1 k) :=
          (continuous_apply k).comp continuous_fst
        filter_upwards [h'.continuousAt.eventually ((isClosed_singleton (x := (⊤ : ℝ≥0∞))).isOpen_compl.mem_nhds (show b k ∈ ({⊤} : Set ℝ≥0∞)ᶜ from h))] with p hne
        exact fun e => (hne e).elim
      filter_upwards [ha] with p h
      ext k
      simp only [cuts, Set.mem_ofPred_eq]
      by_cases hk : p.1 k = ⊤
      · rw [same k (h k hk)]
      · simp [hk]
    have hd : ContinuousAt (fun p : Chart n => gapSum p.1 i - gapSum p.1 j) (b,x,u) := by
      simp only [gapSum, ← Finset.sum_sub_distrib]
      have sumCont (f : Fin n → Chart n → ℝ)
          (h : ∀ k ∈ Finset.univ, ContinuousAt (f k) (b,x,u)) :
          ContinuousAt (fun p => ∑ k, f k p) (b,x,u) :=
        tendsto_finsetSum (a := fun k => f k (b,x,u)) Finset.univ h
      apply sumCont
      intro k _
      by_cases hk : b k = ⊤
      · simp only [same k hk, sub_self]
        exact continuousAt_const
      have ht : ContinuousAt (fun p : Chart n => (p.1 k).toReal) (b,x,u) :=
        (ENNReal.continuousAt_toReal hk).comp (f := fun p : Chart n => p.1 k) (x := (b,x,u))
          ((continuous_apply k).comp continuous_fst).continuousAt
      split_ifs
      · exact ht.sub ht
      · exact ht.sub continuousAt_const
      · exact continuousAt_const.sub ht
      · exact continuousAt_const.sub continuousAt_const
    let T : Chart n → Chart n := fun p =>
      (p.1,p.2.1 + (gapSum p.1 i - gapSum p.1 j),p.2.2)
    have ht : ContinuousAt T (b,x,u) :=
      continuousAt_fst.prodMk ((continuousAt_snd.fst.add hd).prodMk continuousAt_snd.snd)
    filter_upwards [near, ht.preimage_mem_nhds (hs.mem_nhds hp)] with p h₁ h₂
    exact ⟨T p,h₂,((eqChart j i _ _ _ _ _ _).mpr ⟨rfl,h₁,rfl,rfl⟩).symm⟩
  · intro z
    induction z using Quotient.inductionOn with
    | _ p => exact ⟨p.1,p.2.2,rfl⟩
  · intro b k
    have hc : cuts b k.castSucc = cuts b k.succ ↔ b k ≠ ⊤ := by
      constructor
      · intro h e
        have hmem : k ∈ cuts b k.succ := ⟨show k.val < k.val + 1 from Nat.lt_succ_self _,e⟩
        rw [← h] at hmem
        exact (lt_irrefl _) hmem.1
      · intro h
        ext t
        by_cases ht : t = k
        · simp [ht,cuts,h]
        simp only [cuts,Set.mem_ofPred_eq, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        exact and_congr_left' (by omega)
    have hg : gapSum b k.succ - gapSum b k.castSucc = (b k).toReal := by
      unfold gapSum
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · rw [if_pos (show k.castSucc < k.succ from Nat.lt_succ_self k.val),
          if_neg (lt_irrefl _), sub_zero]
      · intro t _ ht
        have h : t.castSucc < k.succ ↔ t.castSucc < k.castSucc := by
          change t.val < k.val + 1 ↔ t.val < k.val
          omega
        simp only [h, sub_self]
      · simp
    refine ⟨hc, fun h x u => (eqChart _ _ _ _ _ _ _ _).mpr
      ⟨rfl,hc.mpr h,by rw [hg],rfl⟩, ?_⟩
    rw [eqChart,hc,hg]
    constructor
    · rintro ⟨_,h,e,_⟩
      rw [zero_add] at e
      exact (ENNReal.toReal_eq_zero_iff _ |>.mp e.symm).resolve_right h
    · intro h
      simp [h]
