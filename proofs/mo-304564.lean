import OMAStatements.S_mo_304564
import Mathlib

/-!
Sorting preserves content and puts the stops in descending order.
A chain of length k ending at e removes exactly one copy of each
integer in the interval (e-k,e]. Its positive length pays for the
next recursive call. On consecutive singletons it consumes the list.
-/

open OMA.S_mo_304564 in
theorem OMA.solution : type_of% @OMA.S_mo_304564.main := by
  refine ⟨⟨fun a h => lt_irrefl _ h.1, fun a b h g => lt_asymm h.1 g.1, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · have l : ∀ m, IsLanglandsOrdered m ↔ m.Pairwise (fun a b => ¬ Precedes a b) := by
      intro m
      induction m with
      | nil => simp [IsLanglandsOrdered]
      | cons a m ih => rw [IsLanglandsOrdered, List.pairwise_cons, ih]
    have z : ∀ m, IsZelevinskyOrdered m ↔ m.Pairwise (fun a b => ¬ Precedes b a) := by
      intro m
      induction m with
      | nil => simp [IsZelevinskyOrdered]
      | cons a m ih => rw [IsZelevinskyOrdered, List.pairwise_cons, ih]
    intro m
    rw [l, z, List.pairwise_reverse]
  · let R := fun a b : Segment => b.stop ≤ a.stop
    have mem : ∀ a m b, b ∈ insertSeg a m ↔ b = a ∨ b ∈ m := by
      intro a m b
      induction m with
      | nil => simp [insertSeg]
      | cons c m ih =>
        rw [insertSeg]
        split
        · exact List.mem_cons
        · rw [List.mem_cons, ih, List.mem_cons, or_left_comm]
    have ins : ∀ a m, List.Pairwise R m → List.Pairwise R (insertSeg a m) ∧
        ∀ x, msegContent (insertSeg a m) x = segCount a x + msegContent m x := by
      intro a m
      induction m with
      | nil => simp [insertSeg, msegContent]
      | cons b m ih =>
        intro h
        obtain ⟨hb,hm⟩ := List.pairwise_cons.mp h
        rw [insertSeg]
        split
        next he =>
          simp only [segGe, decide_eq_true_eq] at he
          refine ⟨List.pairwise_cons.mpr ⟨?_, h⟩, fun x => rfl⟩
          intro c hc
          have hab : b.stop ≤ a.stop := by omega
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hab
          · exact le_trans (hb c hc) hab
        next he =>
          simp only [segGe, decide_eq_true_eq] at he
          refine ⟨List.pairwise_cons.mpr ⟨?_, (ih hm).1⟩, ?_⟩
          · intro c hc
            rcases (mem a m c).mp hc with rfl | hc
            · exact le_of_not_gt fun h' => he (.inl h')
            · exact hb c hc
          · intro x
            rw [msegContent, (ih hm).2, msegContent, Nat.add_left_comm]
    have sorted : ∀ m, List.Pairwise R (sortLanglands m) ∧
        ∀ x, msegContent (sortLanglands m) x = msegContent m x := by
      intro m
      induction m with
      | nil => simp [sortLanglands]
      | cons a m ih =>
        rw [sortLanglands]
        exact ⟨(ins a _ ih.1).1, fun x => by rw [(ins a _ ih.1).2, ih.2, msegContent]⟩
    intro m
    refine ⟨?_, (sorted m).2⟩
    suffices ∀ t, List.Pairwise R t → IsLanglandsOrdered t from this _ (sorted m).1
    intro t
    induction t with
    | nil => simp [IsLanglandsOrdered]
    | cons a t ih =>
      rw [List.pairwise_cons, IsLanglandsOrdered]
      exact fun h => ⟨fun b hb g => (not_lt.mpr (h.1 b hb)) g.2.2, ih h.2⟩
  · have pick : ∀ e o m,
        match pickMaxStart e o m with
        | none => ∀ a ∈ m, isEligible e o a ≠ true
        | some (a,t) => isEligible e o a = true ∧
          msegWeight m = segLen a + msegWeight t ∧
          ∀ x, msegContent m x = segCount a x + msegContent t x := by
      intro e o m
      induction m with
      | nil => simp [pickMaxStart]
      | cons b m ih =>
        rw [pickMaxStart]
        cases hp : pickMaxStart e o m with
        | none =>
          rw [hp] at ih
          by_cases h : isEligible e o b = true
          · simp [h, msegWeight, msegContent]
          · simp [h]
            simpa using (show ∀ a ∈ m, isEligible e o a ≠ true from ih)
        | some p =>
          obtain ⟨a,t⟩ := p
          rw [hp] at ih
          obtain ⟨ha,hw,hc⟩ := ih
          by_cases h : isEligible e o b = true
          · by_cases g : a.start < b.start
            · simp [h, g, msegWeight, msegContent]
            · simp [h, g, ha, msegWeight, msegContent, hw, hc, Nat.add_left_comm]
          · simp [h, ha, msegWeight, msegContent, hw, hc, Nat.add_left_comm]
    have chain : ∀ n e o m,
        let r := mwChainAux n e o m
        msegWeight m = r.1 + msegWeight r.2 ∧
        ∀ x, msegContent m x =
          (if e - (r.1 : ℤ) < x ∧ x ≤ e then 1 else 0) + msegContent r.2 x := by
      intro n
      induction n with
      | zero => intro e o m; simp [mwChainAux]
      | succ n ih =>
        intro e o m
        have hp := pick e o m
        rw [mwChainAux]
        cases h : pickMaxStart e o m with
        | none => simp
        | some p =>
          obtain ⟨a,t⟩ := p
          rw [h] at hp
          obtain ⟨ha,hw,hc⟩ := hp
          have he : a.stop = e := by
            simp only [isEligible, Bool.and_eq_true, decide_eq_true_eq] at ha
            exact ha.1
          have al := a.le
          have step : msegWeight m = 1 + msegWeight (truncateRight a t) ∧
              ∀ x, msegContent m x =
                (if x = e then 1 else 0) + msegContent (truncateRight a t) x := by
            constructor
            · rw [hw, segLen, truncateRight]
              split
              · rw [msegWeight, segLen]; dsimp; omega
              · omega
            · intro x
              rw [hc, truncateRight]
              by_cases g : a.start < a.stop
              · rw [dif_pos g, msegContent]
                simp only [segCount]
                split_ifs <;> omega
              · rw [dif_neg g, segCount]
                split_ifs <;> omega
          obtain ⟨iw,ic⟩ := ih (e-1) (some a.start) (truncateRight a t)
          dsimp only
          constructor
          · rw [step.1, iw]; omega
          · intro x
            rw [step.2, ic]
            split_ifs <;> omega
    have mx : ∀ (b : Segment) t, maxStopAux b.stop t = b.stop ∨
        ∃ a ∈ t, a.stop = maxStopAux b.stop t := by
      intro b t
      induction t generalizing b with
      | nil => exact .inl rfl
      | cons c t ih =>
        rw [maxStopAux]
        split
        · rcases ih c with h | ⟨a,ha,h⟩
          · exact .inr ⟨c, by simp, h.symm⟩
          · exact .inr ⟨a,List.mem_cons_of_mem _ ha,h⟩
        · rcases ih b with h | ⟨a,ha,h⟩
          · exact .inl h
          · exact .inr ⟨a,List.mem_cons_of_mem _ ha,h⟩
    have pos : ∀ m (h : m ≠ []),
        0 < (mwChainAux (msegWeight m) (maxStop m h) none m).1 := by
      intro m h
      obtain _ | ⟨b,t⟩ := m
      · contradiction
      let e := maxStop (b::t) h
      have ex : ∃ a ∈ b::t, a.stop = e := by
        rcases mx b t with g | ⟨a,ha,g⟩
        · exact ⟨b,by simp,g.symm⟩
        · exact ⟨a,List.mem_cons_of_mem _ ha,g⟩
      change 0 < (mwChainAux (msegWeight (b::t)) e none (b::t)).1
      rw [msegWeight, segLen, Nat.succ_add, mwChainAux]
      cases hp : pickMaxStart e none (b::t) with
      | none =>
        have g := pick e none (b::t)
        rw [hp] at g
        obtain ⟨a,ha,he⟩ := ex
        exact (g a ha (by simp [isEligible, he])).elim
      | some p => cases p; exact Nat.succ_pos _
    suffices ∀ n m, msegWeight m ≤ n →
        (∀ x, msegContent (mwDualAux n m) x = msegContent m x) ∧
        msegWeight (mwDualAux n m) = msegWeight m from fun m => this _ m le_rfl
    intro n
    induction n with
    | zero =>
      intro m hm
      cases m with
      | nil => exact ⟨fun _ => rfl,rfl⟩
      | cons a t => simp [msegWeight, segLen] at hm
    | succ n ih =>
      intro m hm
      rw [mwDualAux]
      split
      · subst m; exact ⟨fun _ => rfl,rfl⟩
      next h =>
        have hp := pos m h
        obtain ⟨hw,hc⟩ := chain (msegWeight m) (maxStop m h) none m
        dsimp only
        split
        next hk => omega
        next k hk =>
          rw [hk] at hw
          obtain ⟨ic,iw⟩ := ih (mwChainAux (msegWeight m) (maxStop m h) none m).2 (by omega)
          constructor
          · intro x
            rw [msegContent, ic, hc x, hk, segCount]
            dsimp only
            split_ifs <;> omega
          · rw [msegWeight, iw, segLen]
            dsimp only
            omega
  · have one : ∀ d (a b : ℤ) (h : a ≤ b), (b-a).toNat = d →
        mwDualAux (d+1) [⟨a,b,h⟩] = singletonChainAux b d := by
      intro d
      induction d with
      | zero =>
        intro a b h hd
        have : a = b := by omega
        subst a
        have step : mwChainAux (msegWeight [⟨b,b,h⟩]) b none [⟨b,b,h⟩] =
            (1, []) := by
          simp [msegWeight, segLen, mwChainAux, pickMaxStart, isEligible, truncateRight]
        rw [mwDualAux, dif_neg (by simp)]
        simp only [maxStop, maxStopAux, singletonChainAux]
        split
        next hk => rw [step] at hk; contradiction
        next k hk =>
          rw [step] at hk
          have : k = 0 := by omega
          subst k
          simp [mwDualAux]
      | succ d ih =>
        intro a b h hd
        have hab : a < b := by omega
        have ht : a ≤ b-1 := by omega
        have step : mwChainAux (msegWeight [⟨a,b,h⟩]) b none [⟨a,b,h⟩] =
            (1, [⟨a,b-1,ht⟩]) := by
          simp [msegWeight, segLen, hd, mwChainAux, pickMaxStart, isEligible,
            truncateRight, hab]
        rw [mwDualAux, dif_neg (by simp)]
        simp only [maxStop, maxStopAux, singletonChainAux]
        split
        next hk => rw [step] at hk; contradiction
        next k hk =>
          rw [step] at hk
          have : k = 0 := by omega
          subst k
          simp only [step, Nat.cast_zero, sub_zero]
          exact congrArg (List.cons _) (ih a (b-1) ht (by omega))
    have low : ∀ d b, msegWeight (singletonChainAux b d) = d+1 ∧
        ∀ e : ℤ, b < e → maxStopAux e (singletonChainAux b d) = e ∧
          ∀ o, pickMaxStart e o (singletonChainAux b d) = none := by
      intro d
      induction d with
      | zero =>
        intro b
        refine ⟨by simp [singletonChainAux, msegWeight, segLen], ?_⟩
        intro e h
        simp [singletonChainAux, maxStopAux, not_lt.mpr h.le, pickMaxStart, isEligible, h.ne]
      | succ d ih =>
        intro b
        refine ⟨?_, ?_⟩
        · rw [singletonChainAux, msegWeight, (ih (b-1)).1, segLen]
          dsimp only
          omega
        · intro e h
          obtain ⟨hm,hp⟩ := (ih (b-1)).2 e (by omega)
          simp [singletonChainAux, maxStopAux, not_lt.mpr h.le, hm, pickMaxStart,
            hp, isEligible, h.ne]
    have consume : ∀ d b o, (o = none ∨ o = some (b+1)) →
        mwChainAux (d+1) b o (singletonChainAux b d) = (d+1, []) := by
      intro d
      induction d with
      | zero =>
        intro b o ho
        rcases ho with rfl | rfl <;>
          simp [singletonChainAux, mwChainAux, pickMaxStart, isEligible, truncateRight]
      | succ d ih =>
        intro b o ho
        have hp := ((low d (b-1)).2 b (by omega)).2
        have g := ih (b-1) (some b) (.inr (by simp))
        have he : isEligible b o ⟨b,b,le_rfl⟩ = true := by
          rcases ho with rfl | rfl <;> simp [isEligible]
        rw [singletonChainAux, mwChainAux, pickMaxStart, hp]
        simp [he, truncateRight, g]
    rintro ⟨a,b,h⟩
    have f : mwDual [⟨a,b,h⟩] = singletonChain a b h := by
      rw [mwDual, msegWeight, msegWeight, Nat.add_zero, segLen]
      exact one _ a b h rfl
    refine ⟨f, ?_⟩
    rw [f]
    apply and_self_iff.mpr
    let d := (b-a).toNat
    have hn : singletonChainAux b d ≠ [] := by cases d <;> simp [singletonChainAux]
    have hm : maxStop (singletonChainAux b d) hn = b := by
      generalize d = k at hn ⊢
      cases k with
      | zero => rfl
      | succ k => exact ((low k (b-1)).2 b (by omega)).1
    have empty : mwDualAux d [] = [] := by cases d <;> simp [mwDualAux]
    change mwDual (singletonChainAux b d) = _
    rw [mwDual, (low d b).1, mwDualAux, dif_neg hn]
    have ha : b - (d : ℤ) = a := by dsimp [d]; omega
    dsimp only
    have step : mwChainAux (msegWeight (singletonChainAux b d))
        (maxStop (singletonChainAux b d) hn) none (singletonChainAux b d) = (d+1, []) := by
      rw [hm, (low d b).1]
      exact consume d b none (.inl rfl)
    split
    next hk => rw [step] at hk; omega
    next k hk =>
      rw [step] at hk
      have : k = d := by omega
      subst k
      rw [step]
      simp only [hm, empty, ha]
  · dsimp only
    refine ⟨by decide +kernel, by decide +kernel, by unfold Precedes; decide, ?_, ?_,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
    · simp [IsLanglandsOrdered, Precedes]
    · simp [IsZelevinskyOrdered, Precedes]
