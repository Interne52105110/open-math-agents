import OMAStatements.S_mo_472338
import Mathlib

/-!
Decide the initial coordinates inside a fixed stage, then split to append
each requested bit. Directedness ensures agreement in a filter. In the
product use incompatibility with the first witness for the second bit.
-/

open OMA.S_mo_472338 in
theorem OMA.solution : type_of% @OMA.S_mo_472338.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro P T
    have down {p q : P.Carrier} {n : ℕ} {b : Bool} (h : P.le q p)
        (hp : ForcesBit T p n b) : ForcesBit T q n b := by
      cases b
      · exact T.down0 h hp
      · exact T.down1 h hp
    have splitBit {n : ℕ} {p : P.Carrier} (hp : T.inStage n p) (b : Bool) :
        ∃ q, P.le q p ∧ T.inStage (n+1) q ∧ ForcesBit T q n b := by
      cases b
      · exact T.split0 hp
      · exact T.split1 hp
    have snoc {p q : P.Carrier} {s : List Bool} {b : Bool}
        (hq : P.le q p) (hs : ForcesSeq T p s) (hb : ForcesBit T q s.length b) :
        ForcesSeq T q (s ++ [b]) := by
      intro i hi
      rw [List.get_eq_getElem]
      by_cases h : i < s.length
      · rw [List.getElem_append_left h]
        exact down hq (hs i h)
      · simp only [List.length_append, List.length_cons, List.length_nil] at hi
        have he : i = s.length := by omega
        subst i
        rw [List.getElem_append_right le_rfl]
        simpa using hb
    refine ⟨?_, ?_, ?_⟩
    · intro D hd p
      obtain ⟨k, hk⟩ := T.finite_support p
      have initial (n : ℕ) (hn : n ≤ k) :
          ∃ q s, P.le q p ∧ T.inStage k q ∧ List.length s = n ∧ ForcesSeq T q s := by
        induction n with
        | zero => exact ⟨p, [], P.le_refl p, hk, rfl, fun i h => by simp at h⟩
        | succ n ih =>
          obtain ⟨q, s, hq, hstage, hl, hs⟩ := ih (by omega)
          obtain ⟨r, hr, hst, hbit⟩ := T.decide_in_stage (n := n) hn hstage
          have ex : ∃ b, ForcesBit T r n b := hbit.elim
            (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
          obtain ⟨b, hb⟩ := ex
          exact ⟨r, s ++ [b], P.le_trans hr hq, hst, by simp [hl],
            snoc hr hs (by rw [hl]; exact hb)⟩
      obtain ⟨q, s, hq, hst, hl, hs⟩ := initial k le_rfl
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hd s
      have extend (v : List Bool) :
          ∃ r, P.le r q ∧ T.inStage (s ++ v).length r ∧ ForcesSeq T r (s ++ v) := by
        induction v using List.reverseRecOn with
        | nil => simpa using (show ∃ r, P.le r q ∧ T.inStage s.length r ∧ ForcesSeq T r s
            from ⟨q, P.le_refl q, hl.symm ▸ hst, hs⟩)
        | append_singleton v b ih =>
          obtain ⟨r, hr, hstage, hv⟩ := ih
          obtain ⟨t, ht, hst', hb⟩ := splitBit hstage b
          rw [← List.append_assoc]
          exact ⟨t, P.le_trans ht hr, by simpa [Nat.add_assoc] using hst', snoc ht hv hb⟩
      obtain ⟨r, hr, _, hforce⟩ := extend u
      exact ⟨r, P.le_trans hr hq, s ++ u, hu, hforce⟩
    · intro x p
      obtain ⟨n, hn⟩ := T.finite_support p
      obtain ⟨q, hq, _, hb⟩ := splitBit hn (!x n)
      exact ⟨q, hq, n, hb⟩
    · intro G Ds hG dec meet
      have ex (n : ℕ) : ∃ b, ∃ p, G p ∧ ForcesBit T p n b := by
        obtain ⟨p, hp, h | h⟩ := dec n
        · exact ⟨false, p, hp, h⟩
        · exact ⟨true, p, hp, h⟩
      choose c hc using ex
      have agree (n : ℕ) (b : Bool) (p : P.Carrier) (hp : G p)
          (hb : ForcesBit T p n b) : b = c n := by
        obtain ⟨q, hq, h⟩ := hc n
        obtain ⟨r, _, hr, hr'⟩ := hG.directed hp hq
        have h₁ := down hr hb
        have h₂ := down hr' h
        generalize c n = a at h₂ ⊢
        cases b <;> cases a
        · rfl
        · exact (T.disjoint n r ⟨h₁, h₂⟩).elim
        · exact (T.disjoint n r ⟨h₂, h₁⟩).elim
        · rfl
      refine ⟨c, hc, ?_, ?_⟩
      · intro d hd
        funext n
        obtain ⟨p, hp, hb⟩ := hd n
        exact agree n _ p hp hb
      · intro D hd
        obtain ⟨p, hp, s, hs, hforce⟩ := meet D hd
        have eq (v : List Bool) (hv : ForcesSeq T p v) : initSeg c v.length = v := by
          induction v using List.reverseRecOn with
          | nil => rfl
          | append_singleton v b ih =>
            have hv' : ForcesSeq T p v := by
              intro i hi
              have ha := hv i (by simpa using Nat.lt_succ_of_lt hi)
              rw [List.get_eq_getElem, List.getElem_append_left hi] at ha
              exact ha
            have hb := hv v.length (by simp)
            rw [List.get_eq_getElem, List.getElem_append_right le_rfl] at hb
            have he := agree v.length b p hp (by simpa using hb)
            rw [List.length_append, List.length_singleton, initSeg, ih hv', ← he]
        exact ⟨s.length, by rw [eq s hforce]; exact hs⟩
  · intro Q
    let R := fun n => (Q n).toForcingPoset
    let stage (k : ℕ) (p : FSProdElem R) := ∀ i, k ≤ i → p.val i = (R i).top
    have update {n k : ℕ} {p : FSProdElem R} (hn : n < k) (hp : stage k p)
        (x : (R n).Carrier) (hx : (R n).le x (p.val n)) :
        ∃ q : FSProdElem R, (fsProdPoset R).le q p ∧ stage k q ∧ q.val n = x := by
      let f := Function.update p.val n x
      have hf (i : ℕ) (hi : k ≤ i) : f i = (R i).top := by
        unfold f
        rw [Function.update_of_ne (show i ≠ n by omega), hp i hi]
      refine ⟨⟨f, ⟨k, hf⟩⟩, ?_, hf, Function.update_self ..⟩
      intro i
      change (R i).le (f i) (p.val i)
      unfold f
      by_cases hi : i = n
      · subst i
        rw [Function.update_self]
        exact hx
      · rw [Function.update_of_ne hi]
        exact (R i).le_refl _
    have mono {m n : ℕ} {p : FSProdElem R} (h : m ≤ n) (hp : stage m p) :
        stage n p := fun i hi => hp i (h.trans hi)
    refine ⟨{ inStage := stage
              inStage_mono := mono
              finite_support := fun p => p.supp_bound
              F0 := fun n p => (R n).le (p.val n) (Q n).witness0
              F1 := fun n p => Incompat (R n) (p.val n) (Q n).witness0
              disjoint := fun n p h => h.2 ⟨p.val n, (R n).le_refl _, h.1⟩
              down0 := fun {n p q} h hp => (R n).le_trans (h n) hp
              down1 := ?_
              decide_in_stage := ?_
              split0 := ?_
              split1 := ?_ }, fun _ _ => Iff.rfl⟩
    · rintro n p q h hp ⟨x, hx, hw⟩
      exact hp ⟨x, (R n).le_trans hx (h n), hw⟩
    · intro n k p hn hp
      by_cases h : Compat (R n) (p.val n) (Q n).witness0
      · obtain ⟨x, hx, hw⟩ := h
        obtain ⟨q, hq, hs, he⟩ := update hn hp x hx
        exact ⟨q, hq, hs, Or.inl (he.symm ▸ hw)⟩
      · exact ⟨p, (fsProdPoset R).le_refl p, hp, Or.inr h⟩
    · intro n p hp
      obtain ⟨q, hq, hs, he⟩ := update (Nat.lt_succ_self n) (mono (Nat.le_succ n) hp)
        (Q n).witness0 (by rw [hp n le_rfl]; exact (R n).le_top _)
      exact ⟨q, hq, hs, by rw [he]; exact (R n).le_refl _⟩
    · intro n p hp
      obtain ⟨q, hq, hs, he⟩ := update (Nat.lt_succ_self n) (mono (Nat.le_succ n) hp)
        (Q n).witness1 (by rw [hp n le_rfl]; exact (R n).le_top _)
      refine ⟨q, hq, hs, ?_⟩
      rw [he]
      rintro ⟨x, hx, hw⟩
      exact (Q n).incompat_witnesses ⟨x, hw, hx⟩
  · intro S
    have strict {m n : ℕ} (h : m < n) : S.lt (S.cofinal m) (S.cofinal n) := by
      change m + 1 ≤ n at h
      induction n, h using Nat.le_induction with
      | base => exact S.cofinal_strict m
      | succ k _ ih => exact S.lt_trans ih (S.cofinal_strict k)
    refine ⟨{ inStage := fun n => S.stage (S.cofinal n)
              inStage_mono := ?_
              finite_support := ?_
              F0 := S.stepF0
              F1 := S.stepF1
              disjoint := S.step_disjoint
              down0 := S.step_down0
              down1 := S.step_down1
              decide_in_stage := fun h => S.step_decide (strict h)
              split0 := S.step_split0
              split1 := S.step_split1 }, rfl, rfl⟩
    · intro m n p h hp
      rcases h.eq_or_lt with rfl | hl
      · exact hp
      · exact S.stage_mono (strict hl) hp
    · intro p
      obtain ⟨i, hi⟩ := S.finite_support p
      obtain ⟨n, hn⟩ := S.cofinal_unbounded i
      exact ⟨n, S.stage_mono hn hi⟩
