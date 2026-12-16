import OMAStatements.S_mo_144020
import Mathlib

/-!
Anticommutation follows by comparing signs after inserting one index.
For the monomial contraction, fix the least active coordinate. The term
at that coordinate gives the identity and the other terms cancel in pairs.
-/

open OMA.S_mo_144020 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_144020.main := by
  classical
  have ins {c : ℕ} (i j : Fin c) (s : Finset (Fin c)) (hi : i ∉ s) :
      koszulSign j (insert i s) = if i < j then -koszulSign j s else koszulSign j s := by
    unfold koszulSign
    rw [filter_insert]
    split
    · rw [card_insert_of_notMem (by simp [hi]), pow_succ, mul_neg_one]
    · rfl
  have sq {c : ℕ} (i : Fin c) (s : Finset (Fin c)) :
      koszulSign i s * koszulSign i s = 1 := by
    unfold koszulSign
    rw [← mul_pow]
    simp
  have anti {c : ℕ} {M : Type} [AddCommGroup M] (i j : Fin c) (w : KoszulChain c M) :
      koszulContr i (koszulContr j w) = -koszulContr j (koszulContr i w) := by
    funext s
    by_cases hi : i ∈ s
    · simp [koszulContr, hi]
    by_cases hj : j ∈ s
    · simp [koszulContr, hj]
    by_cases h : i = j
    · subst j; simp [koszulContr]
    simp only [koszulContr, hi, hj, mem_insert, h, Ne.symm h, or_self, if_false, Pi.neg_apply,
      ins i j s hi, ins j i s hj, smul_smul]
    rw [insert_comm i j]
    rcases lt_or_gt_of_ne h with e | e <;> simp [e, e.not_gt, mul_comm]
  have car {c : ℕ} {M : Type} [AddCommGroup M] (i j : Fin c) (w : KoszulChain c M) :
      koszulContr i (koszulWedge j w) + koszulWedge j (koszulContr i w) =
        if i = j then w else 0 := by
    funext s
    by_cases e : i = j
    · subst j
      by_cases h : i ∈ s
      · have a := ins i i (s.erase i) (notMem_erase i s)
        rw [insert_erase h, if_neg (lt_irrefl _)] at a
        simp [koszulContr, koszulWedge, h, insert_erase h, ← a, smul_smul, sq]
      · simp [koszulContr, koszulWedge, h, ins i i s h, smul_smul, sq]
    by_cases hi : i ∈ s
    · simp [koszulContr, koszulWedge, hi, e]
    by_cases hj : j ∈ s
    · have a := ins j i (s.erase j) (notMem_erase j s)
      rw [insert_erase hj] at a
      simp only [Pi.add_apply, koszulContr, koszulWedge, hi, hj, mem_insert, mem_erase,
        e, Ne.symm e, false_or, if_true, if_false, and_false, Pi.zero_apply,
        ins i j s hi, erase_insert_of_ne e, smul_smul]
      rw [a]
      rcases lt_or_gt_of_ne e with l | l <;> simp [l, l.not_gt, mul_comm]
    · simp [koszulContr, koszulWedge, hj, e, Ne.symm e]
  have degW {c : ℕ} {M : Type} [AddCommGroup M] (i : Fin c) (q : ℕ)
      (w : KoszulChain c M) (h : IsHomog q w) : IsHomog (q+1) (koszulWedge i w) := by
    intro s hs
    by_cases hi : i ∈ s
    · have he := card_erase_add_one hi
      simp [koszulWedge, hi, h _ (show (s.erase i).card ≠ q by omega)]
    · simp [koszulWedge, hi]
  have degI {c : ℕ} {M : Type} [AddCommGroup M] (i : Fin c) (q : ℕ)
      (w : KoszulChain c M) (h : IsHomog (q+1) w) : IsHomog q (koszulContr i w) := by
    intro s hs
    by_cases hi : i ∈ s
    · simp [koszulContr, hi]
    · simp [koszulContr, hi, h _ (show (insert i s).card ≠ q+1 by
        rw [card_insert_of_notMem hi]; omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c D M _ _ _ x hx
    let I (i : Fin c) : KoszulChain c M →+ KoszulChain c M :=
      ⟨⟨koszulContr i, by ext s; simp [koszulContr]⟩,
        by intro a b; ext s; by_cases h : i ∈ s <;> simp [koszulContr, h, smul_add]⟩
    let W (i : Fin c) : KoszulChain c M →+ KoszulChain c M :=
      ⟨⟨koszulWedge i, by ext s; simp [koszulWedge]⟩,
        by intro a b; ext s; by_cases h : i ∈ s <;> simp [koszulWedge, h, smul_add]⟩
    have si (i : Fin c) (r : D) (w : KoszulChain c M) : I i (r • w) = r • I i w := by
      funext s
      change koszulContr i (r • w) s = r • koszulContr i w s
      by_cases h : i ∈ s <;> simp [koszulContr, h, smul_comm r (koszulSign i s)]
    have sw (i : Fin c) (r : D) (w : KoszulChain c M) : W i (r • w) = r • W i w := by
      funext s
      change koszulWedge i (r • w) s = r • koszulWedge i w s
      by_cases h : i ∈ s <;> simp [koszulWedge, h, smul_comm r (koszulSign i s)]
    let d : KoszulChain c M →+ KoszulChain c M := {
      toFun := fun w => ∑ i, x i • I i w
      map_zero' := by simp
      map_add' := by intro a b; simp [smul_add, sum_add_distrib] }
    have de (w) : koszulDiff x w = d w := by
      funext s
      change _ = (∑ i, x i • I i w) s
      rw [Finset.sum_apply]
      rfl
    have formula (w) : d w = ∑ i, x i • I i w := rfl
    have iw (j : Fin c) (w) : d (W j w) + W j (d w) = x j • w := by
      rw [formula, formula, map_sum]
      simp_rw [sw]
      rw [← sum_add_distrib]
      simp_rw [← smul_add, show ∀ i, I i (W j w) + W j (I i w) = if i = j then w else 0
        from fun i => car i j w]
      simp
    have idc (j : Fin c) (w) : d (I j w) = -I j (d w) := by
      rw [formula, formula, map_sum, ← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [si, show I i (I j w) = -I j (I i w) from anti i j w, smul_neg]
    have ds (r : D) (hr : ∀ i, x i * r = r * x i) (w) : d (r • w) = r • d w := by
      rw [formula, formula, Finset.smul_sum]
      apply sum_congr rfl
      intro i _
      rw [si, ← mul_smul, ← mul_smul, hr]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w
      have aux (s : Finset (Fin c)) :
          (∑ i ∈ s, ∑ j ∈ s, (x i * x j) • I i (I j w)) = 0 := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have z : I a (I a w) = 0 := by
            funext t
            change koszulContr a (koszulContr a w) t = 0
            simp [koszulContr]
          simp_rw [sum_insert ha]
          rw [z, smul_zero, zero_add, sum_add_distrib, ih, add_zero, ← sum_add_distrib]
          apply sum_eq_zero
          intro i _
          rw [hx a i, show I a (I i w) = -I i (I a w) from anti a i w, smul_neg,
            neg_add_cancel]
      rw [de, de, formula, formula]
      simp_rw [map_sum, Finset.smul_sum, si, ← mul_smul]
      exact aux univ
    · intro q w h s hs
      exact sum_eq_zero fun i _ => by rw [degI i q w h s hs, smul_zero]
    · intro j w s
      rw [de, de]
      exact congrFun (iw j w) s
    · intro θ A ht ha
      let L (w : KoszulChain c M) :=
        θ • w + ∑ j, ∑ k, A j k • W k (I j w)
      have leq (w) : koszulLieLift θ A w = L w := by
        funext s
        simp only [L, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
        rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro q w hw s hs
        unfold koszulLieLift
        rw [hw s hs, smul_zero, zero_add]
        apply sum_eq_zero
        intro j _
        apply sum_eq_zero
        intro k _
        cases q with
        | zero =>
          have e : koszulContr j w = 0 := by
            funext t
            simp [koszulContr, hw (insert j t) (by simp)]
          simp [e, koszulWedge]
        | succ n => rw [degW k n _ (degI j n w hw) s hs, smul_zero]
      · intro w
        rw [leq, de, de, leq]
        have e (j k) : d (W k (I j w)) = x k • I j w + W k (I j (d w)) := by
          have t := iw k (I j w)
          rw [idc, map_neg, ← sub_eq_add_neg] at t
          exact sub_eq_iff_eq_add.mp t
        unfold L
        rw [map_add, map_sum]
        simp_rw [map_sum, fun j k => ds (A j k) (fun i => ha i j k), e, smul_add, sum_add_distrib]
        rw [← add_assoc]
        congr 1
        rw [formula, formula, Finset.smul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        rw [si, ← mul_smul, ← mul_smul, add_comm, ← eq_sub_iff_add_eq] 
        rw [← sub_smul, ht, sum_smul]
        apply sum_congr rfl
        intro k _
        rw [← mul_smul, ha]
      · intro f w s hf
        change koszulLieLift θ A (f • w) s = _
        rw [leq, leq]
        have e : L (f • w) = f • L w + (θ * f - f * θ) • w := by
          unfold L
          simp only [si, sw, smul_add, Finset.smul_sum, ← mul_smul, hf, sub_smul]
          abel
        exact congrFun e s
      · intro f w s
        simp only [koszulLieLift, mul_smul, smul_add, Finset.smul_sum]
    · intro ξ B hb w s
      let H (v : KoszulChain c M) := ∑ k, W k (ξ k • v)
      have he (v) : koszulNullHomotopy ξ v = H v := by
        funext t
        unfold H
        rw [Finset.sum_apply]
        rfl
      rw [he, de, de, he]
      have eq : d (H w) + H (d w) = koszulLieLift (∑ k, x k * ξ k) B w := by
        have lie : koszulLieLift (∑ k, x k * ξ k) B w =
            (∑ k, x k * ξ k) • w + ∑ j, ∑ k, B j k • W k (I j w) := by
          funext t
          simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
          rfl
        rw [lie, sum_comm (f := fun j k => B j k • W k (I j w)), sum_smul,
          ← sum_add_distrib]
        unfold H
        rw [map_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro k _
        rw [eq_sub_iff_add_eq.mpr (iw k (ξ k • w)), mul_smul, sub_eq_add_neg]
        simp only [formula, map_sum, Finset.smul_sum, si, sw, ← hb, sub_smul,
          ← mul_smul, sum_sub_distrib]
        abel
      exact congrFun eq s
  · clear anti car degW degI sq
    intro c B _
    have hom (q : ℕ) (w : KoszulChain c ((Fin c → ℕ) → B)) (h : IsHomog q w) :
        IsHomog (q+1) (pbwHomotopy w) := by
      intro s hs
      funext β
      by_cases e : s.Nonempty
      · have a := card_erase_add_one (min'_mem s e)
        simp [pbwHomotopy, e, h _ (show (s.erase (s.min' e)).card ≠ q by omega)]
      · simp [pbwHomotopy, e]
    have ident (w : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c)) (β : Fin c → ℕ)
        (nz : s ≠ ∅ ∨ β ≠ 0) :
        pbwKoszulDiff (pbwHomotopy w) s β + pbwHomotopy (pbwKoszulDiff w) s β = w s β := by
      let S := s ∪ univ.filter (fun i => β i ≠ 0)
      have ne : S.Nonempty := by
        rcases nz with h | h
        · exact (nonempty_iff_ne_empty.mpr h).mono subset_union_left
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
          exact ⟨i, mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩
      let j := S.min' ne
      have mj : j ∈ s ∨ β j ≠ 0 := by simpa [S] using (min'_mem S ne)
      have ls (i) (hi : i ∈ s) : j ≤ i := min'_le S i (mem_union_left _ hi)
      have lb (i) (hi : β i ≠ 0) : j ≤ i :=
        min'_le S i (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hi⟩))
      have low (i) (hi : i < j) : β i = 0 := by
        by_contra h
        exact hi.not_ge (lb i h)
      have H (v : KoszulChain c ((Fin c → ℕ) → B)) (t : Finset (Fin c)) (γ : Fin c → ℕ)
          (lt : ∀ i ∈ t, j ≤ i) (lg : ∀ i < j, γ i = 0) (act : j ∈ t ∨ γ j ≠ 0) :
          pbwHomotopy v t γ =
            if j ∈ t then v (t.erase j) (Function.update γ j (γ j+1)) else 0 := by
        by_cases ht : t.Nonempty
        · unfold pbwHomotopy
          rw [dif_pos ht]
          by_cases hj : j ∈ t
          · have e := le_antisymm (min'_le t j hj) (lt _ (min'_mem t ht))
            rw [e, if_pos lg, if_pos hj]
          · rw [if_neg hj, if_neg]
            intro h
            exact act.resolve_left hj (h j (lt_of_le_of_ne (lt _ (min'_mem t ht))
              (fun e => hj (e.symm ▸ min'_mem t ht))))
        · simp [pbwHomotopy, ht, show j ∉ t from fun h => ht ⟨j,h⟩]
      have sign (t : Finset (Fin c)) (lt : ∀ i ∈ t, j ≤ i) : koszulSign j t = 1 := by
        have h : t.filter (· < j) = ∅ := by
          ext i
          simp only [mem_filter, notMem_empty, iff_false]
          exact fun e => e.2.not_ge (lt i e.1)
        simp [koszulSign, h]
      let γ := Function.update β j (β j+1)
      let F (i : Fin c) := pbwShift i (koszulContr i (pbwHomotopy w) s) β
      let G (i : Fin c) := if j ∈ s then pbwShift i (koszulContr i w (s.erase j)) γ else 0
      have ge : pbwHomotopy (pbwKoszulDiff w) s β = ∑ i, G i := by
        rw [H _ s β ls low mj]
        by_cases hj : j ∈ s <;> simp [G, hj, pbwKoszulDiff, γ]
      rw [ge]
      change (∑ i, F i) + _ = _
      rw [← sum_add_distrib, sum_eq_single j]
      · by_cases hj : j ∈ s
        · have e := sign (s.erase j) fun i hi => ls i (mem_of_mem_erase hi)
          simp [F, G, pbwShift, koszulContr, hj, e, insert_erase hj, γ,
            Function.update_idem]
        · have pos := Nat.pos_of_ne_zero (mj.resolve_left hj)
          have lt : ∀ i ∈ insert j s, j ≤ i := by
            intro i hi
            rcases mem_insert.mp hi with rfl | h
            · exact le_rfl
            · exact ls i h
          have lg : ∀ i < j, Function.update β j (β j - 1) i = 0 := by
            intro i hi
            rw [Function.update_of_ne hi.ne, low i hi]
          have hh := H w _ _ lt lg (.inl (mem_insert_self _ _))
          have sg := sign s ls
          clear H ge lt lg low lb ls mj hom ins
          simp [F, G, pbwShift, koszulContr, hj, pos, sg,
            hh, Nat.sub_add_cancel pos, Function.update_idem]
      · intro i _ ij
        by_cases hi : i ∈ s
        · simp [F, G, pbwShift, koszulContr, hi, ij]
        by_cases bi : 0 < β i
        · have ji := lb i bi.ne'
          have lt : ∀ k ∈ insert i s, j ≤ k := by
            intro k hk
            rcases mem_insert.mp hk with rfl | h
            · exact ji
            · exact ls k h
          have lg : ∀ k < j, Function.update β i (β i - 1) k = 0 := by
            intro k hk
            rw [Function.update_of_ne (lt_of_lt_of_le hk ji).ne, low k hk]
          have act : j ∈ insert i s ∨ Function.update β i (β i - 1) j ≠ 0 := by
            simp [ij.symm, mj]
          have hh := H w _ _ lt lg act
          clear H ge lt lg low lb ls mj hom sign
          by_cases hj : j ∈ s
          · have a := ins j i (s.erase j) (notMem_erase j s)
            rw [insert_erase hj, if_pos (lt_of_le_of_ne ji ij.symm)] at a
            simp [F, G, pbwShift, koszulContr, hi, bi, hj, ij, ij.symm, γ, hh, a,
              erase_insert_of_ne ij, Function.update_comm ij]
          · simp [F, G, pbwShift, koszulContr, hi, bi, hj, ij.symm, hh]
        · simp [F, G, pbwShift, γ, ij, bi]
      · simp
    have cycle (w : KoszulChain c ((Fin c → ℕ) → B)) (h : pbwKoszulDiff w = 0)
        (z : w ∅ 0 = 0) : pbwKoszulDiff (pbwHomotopy w) = w := by
      funext s β
      by_cases nz : s ≠ ∅ ∨ β ≠ 0
      · have e := ident w s β nz
        rw [h] at e
        simpa [pbwHomotopy] using e
      · push Not at nz
        rw [nz.1, nz.2, z]
        simp [pbwKoszulDiff, pbwShift]
    refine ⟨?_, ?_, ?_⟩
    · intro w s β nz
      exact ident w s β (nz.imp_right fun h e => h (Finsupp.ext (congrFun e)))
    · intro q w h e
      exact ⟨hom _ w h, cycle w e (by rw [h ∅ (by simp)]; rfl)⟩
    · intro w h
      constructor
      · intro z
        refine ⟨_, hom _ w h, cycle w ?_ z⟩
        funext s β
        apply sum_eq_zero
        intro i _
        simp [pbwShift, koszulContr, h (insert i s) (by simp)]
      · rintro ⟨t, _, rfl⟩
        simp [pbwKoszulDiff, pbwShift]
  · clear anti car degW degI sq ins
    intro c Y X M _ _ _ _ ι x hx
    constructor
    · intro q r w s
      unfold koszulDiff
      rw [Finset.mul_sum, Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ s
      · simp [koszulContr, hi]
      · simp only [koszulContr, if_neg hi, koszulMap, smul_eq_mul, zsmul_eq_mul]
        have e := Int.cast_commute (koszulSign i s) (ι q)
        simp only [mul_assoc]
        rw [← mul_assoc ((koszulSign i s : ℤ) : X), e.eq, mul_assoc (ι q),
          ← mul_assoc (x i), ← hx, mul_assoc]
    · intro q r w m s
      refine ⟨mul_smul _ _ _, mul_smul _ _ _, ?_⟩
      simp only [koszulDiff, koszulMap, Finset.sum_smul]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ s
      · simp [koszulContr, hi]
      · simp only [koszulContr, if_neg hi, smul_eq_mul, mul_smul, smul_assoc, koszulMap]
  · clear anti car degW degI sq ins
    have sign (s : Finset (Fin 1)) : koszulSign 0 s = 1 := by
      simp [koszulSign]
    refine ⟨?_, ?_, ?_⟩
    · let w : KoszulChain 1 (Polynomial ℤ) := fun s => if s.card = 1 then 1 else 0
      refine ⟨w, fun s hs => if_neg hs, ?_⟩
      intro h
      have := congrFun h ∅
      simp [polyKoszulDiff, koszulContr, koszulMap, polyEuler, sign, w] at this
      exact Polynomial.X_ne_zero this.symm
    · intro w
      funext s
      by_cases h : (0 : Fin 1) ∈ s <;>
        simp [polyKoszulDiff, polyEulerLift, polyEuler, koszulWedge, koszulContr,
          sign, h, Polynomial.derivative_mul]
      ring
    · intro w s
      by_cases h : (0 : Fin 1) ∈ s <;>
        simp [polyKoszulDiff, polyEulerLift, polyEuler, koszulWedge, koszulContr,
          sign, h, koszulMap, Polynomial.derivative_mul]
      ring
