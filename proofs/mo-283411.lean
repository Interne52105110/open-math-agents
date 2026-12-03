import OMAStatements.S_mo_283411
import Mathlib

/-!
Because steps lift every edge of the region graph, the trace lengths available from a
configuration depend only on its region. If a configuration has traces of every length, some
successor does too (König): otherwise each of the finitely many regions of successors carries a
bound and their sum bounds the traces. Dependent choice would then give an infinite path from the
start, so some length has no trace from the start; traces are downward closed, so the least such
length minus one is the maximum.
-/

open OMA.S_mo_283411 in
theorem OMA.solution : type_of% @OMA.S_mo_283411.main := by
  intro C Q _ step edge region start h1 h2 hno
  have claimA : ∀ c n, HasTrace step c n → ∀ c', region c' = region c → HasTrace step c' n := by
    intro c n h
    induction h with
    | zero _ =>
      intro c' _
      exact HasTrace.zero c'
    | @next c d n hs _ ih =>
      intro c' hc'
      obtain ⟨d', hd', hrd⟩ := h2 c' (region d) (by rw [hc']; exact h1 c d hs)
      exact HasTrace.next hd' (ih d' hrd)
  have down : ∀ c m, HasTrace step c m → ∀ k ≤ m, HasTrace step c k := by
    intro c m h
    induction h with
    | zero c =>
      intro k hk
      rw [Nat.le_zero.1 hk]
      exact HasTrace.zero c
    | next hs _ ih =>
      intro k hk
      rcases k with _ | k
      · exact HasTrace.zero _
      · exact HasTrace.next hs (ih k (by omega))
  have konig : ∀ c, (∀ n, HasTrace step c n) → ∃ d, step c d ∧ ∀ n, HasTrace step d n := by
    intro c hc
    by_contra hne
    have hb : ∀ q, ∃ n, ∀ d, step c d → region d = q → ¬ HasTrace step d n := by
      intro q
      by_cases hq : ∃ d, step c d ∧ region d = q
      · obtain ⟨d, hd, rfl⟩ := hq
        have hPd : ¬ ∀ n, HasTrace step d n := fun hPd => hne ⟨d, hd, hPd⟩
        obtain ⟨n, hn⟩ := not_forall.1 hPd
        exact ⟨n, fun d' _ hd' ht => hn (claimA d' n ht d hd'.symm)⟩
      · exact ⟨0, fun d hd hdq _ => hq ⟨d, hd, hdq⟩⟩
    choose g hg using hb
    have _inst : Fintype Q := Fintype.ofFinite Q
    obtain ⟨d, hd, ht⟩ : ∃ d, step c d ∧ HasTrace step d (∑ q, g q) := by
      have hs := hc (∑ q, g q + 1)
      cases hs with
      | next hs ht => exact ⟨_, hs, ht⟩
    exact hg (region d) d hd rfl
      (down _ _ ht _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)))
  have hP : ¬ ∀ n, HasTrace step start n := by
    intro hP
    choose g hg1 hg2 using konig
    let F : ℕ → {c // ∀ n, HasTrace step c n} := fun n =>
      Nat.rec (motive := fun _ => {c // ∀ n, HasTrace step c n}) ⟨start, hP⟩
        (fun _ x => ⟨g x.1 x.2, hg2 x.1 x.2⟩) n
    exact hno ⟨fun n => (F n).1, rfl, fun n => hg1 (F n).1 (F n).2⟩
  classical
  have h : ∃ n, ¬ HasTrace step start n := not_forall.1 hP
  have hpos : 0 < Nat.find h := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    apply Nat.find_spec h
    rw [h0]
    exact HasTrace.zero start
  refine ⟨Nat.find h - 1, not_not.1 (Nat.find_min h (by omega)), fun m hm => ?_⟩
  by_contra hc
  rw [not_le] at hc
  exact Nat.find_spec h (down _ _ hm _ (by omega))
