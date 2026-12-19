import OMAStatements.S_mo_393949
import Mathlib

/-!
Equal degrees turn the test into equivalence.
Riemann–Roch supplies a candidate and list induction finds the first success.
-/

open OMA.S_mo_393949 in
theorem OMA.solution : type_of% @OMA.S_mo_393949.main := by
  intro D X B l hg hl
  have test (x y) (h : X.deg x = X.deg y) :
      X.test (X.sub x y) = true ↔ X.equiv x y := by
    rw [X.sections, ← X.eq0 x y, X.degSub, h, sub_self]
    constructor
    · rintro ⟨e,he,hd,hq⟩
      rwa [X.eff0 e he hd] at hq
    · exact fun hq => ⟨_, X.effZero, X.degZero, hq⟩
  have find (x) (s : List D) (h : ∃ e ∈ s, X.test (X.sub x e) = true) :
      ∃ e ∈ s, reduceDiv X x s = some e ∧ X.test (X.sub x e) = true := by
    induction s with
    | nil => simp at h
    | cons a s ih =>
      rw [reduceDiv]
      split
      · exact ⟨a, by simp, rfl, by assumption⟩
      · rename_i hn
        obtain ⟨e,he,ht⟩ := h
        rcases List.mem_cons.mp he with rfl | he
        · exact (hn ht).elim
        obtain ⟨b,hb,hf⟩ := ih ⟨e,he,ht⟩
        exact ⟨b,List.mem_cons_of_mem _ hb,hf⟩
  have select (x) (hx : X.deg x = X.deg B) :
      ∃ e ∈ l, reduceDiv X x l = some e ∧ X.equiv x e := by
    obtain ⟨e,he,hd,hq⟩ := (X.sections x).mp (X.rr x (hg.trans_eq hx.symm))
    obtain ⟨a,ha,hf,ht⟩ := find x l ⟨e,(hl e).mpr ⟨he,hd.trans hx⟩,(test x e hd.symm).mpr hq⟩
    exact ⟨a,ha,hf,(test x a (hx.trans ((hl a).mp ha).2.symm)).mp ht⟩
  refine ⟨test, fun d hd => select _ (by rw [X.degPlus, hd, zero_add]), ?_⟩
  intro a b ha hb
  unfold addLabel
  apply select
  rw [X.degSub, X.degPlus, ((hl a).mp ha).2, ((hl b).mp hb).2, add_sub_cancel_right]
