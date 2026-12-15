import OMAStatements.S_mo_278086
import Mathlib

/-!
Syzygies preserve the length bound by iterating the Kupisch inequality.
For the two finite examples compute the second syzygy and tabulate the
longest module at each socle. Hull uniqueness then determines every step.
-/

open OMA.S_mo_278086 in
theorem OMA.solution : type_of% @OMA.S_mo_278086.main := by
  have step (n : ℕ) [NeZero n] (c : ZMod n → ℕ) (hc : IsKupischSeries c)
      (m m' : ZMod n × ℕ) (_ : IsIndec c m) (he : syzygyStep c (some m) = some m') :
      IsIndec c m' := by
    obtain ⟨i,l⟩ := m
    have h (k : ℕ) : c i ≤ c (i+k) + k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, ← add_assoc i (k : ZMod n) 1]
        have := (hc (i+k)).2
        omega
    rw [syzygyStep] at he
    split at he
    · cases he
      have := h l
      simp only [IsIndec]
      omega
    · contradiction
  have noneIt (n : ℕ) [NeZero n] (c : ZMod n → ℕ) (k : ℕ) :
      (syzygyStep c)^[k] none = none := Function.iterate_fixed (show syzygyStep c none = none from rfl) k
  have down (n : ℕ) [NeZero n] (c : ZMod n → ℕ) (hc : IsKupischSeries c)
      (k : ℕ) (m : ZMod n × ℕ) (h : InOmegaK c (k+1) m) : InOmegaK c k m := by
    obtain ⟨x,hx,he⟩ := h
    rw [Function.iterate_succ_apply] at he
    cases e : syzygyStep c (some x) with
    | none => rw [e, noneIt] at he; contradiction
    | some y => exact ⟨y,step n c hc x y hx e,by rwa [e] at he⟩
  have unique (n : ℕ) [NeZero n] (c : ZMod n → ℕ) (m e f : ZMod n × ℕ)
      (he : IsInjHull c m e) (hf : IsInjHull c m f) : e = f := by
    have h := he.2.trans hf.2.symm
    have l := le_antisymm (hf.1.2 e he.1.1 h) (he.1.2 f hf.1.1 h.symm)
    unfold socle at h
    rw [l] at h
    exact Prod.ext (add_right_cancel h) l
  refine ⟨⟨step, down, ?_, ?_, unique, ?_⟩, ?_, ?_⟩
  · intro n _ c k h j m
    have succMem (t : ℕ) (m : ZMod n × ℕ) : InOmegaK c (t+1) m ↔
        ∃ x, InOmegaK c t x ∧ syzygyStep c (some x) = some m := by
      constructor
      · rintro ⟨x,hx,he⟩
        rw [Function.iterate_succ_apply'] at he
        cases e : (syzygyStep c)^[t] (some x) with
        | none => rw [e] at he; change none = some m at he; contradiction
        | some y => exact ⟨y,⟨x,hx,e⟩,by rwa [e] at he⟩
      · rintro ⟨y,⟨x,hx,he⟩,hy⟩
        exact ⟨x,hx,by rw [Function.iterate_succ_apply', he, hy]⟩
    induction j generalizing m with
    | zero => rfl
    | succ j ih =>
      rw [Nat.add_succ, succMem, ← h m, succMem k m]
      exact exists_congr fun x => and_congr (ih x) Iff.rfl
  · intro n _ c m p hc hm hp he
    have periodic (k : ℕ) : (syzygyStep c)^[k*p] (some m) = some m := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, he, ih]
    constructor
    · intro k
      have lower (j : ℕ) (h : InOmegaK c (k+j) m) : InOmegaK c k m := by
        induction j with
        | zero => exact h
        | succ j ih => exact ih (down n c hc _ m h)
      apply lower (k*p-k)
      rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_right k hp)]
      exact ⟨m,hm,periodic k⟩
    · intro k hk
      have e := periodic k
      rw [← Nat.sub_add_cancel (Nat.le_mul_of_pos_right k hp), Function.iterate_add_apply,
        hk, noneIt] at e
      contradiction
  · rintro n _ c m _ _ ⟨e,he,_,rfl⟩ ⟨f,hf,_,rfl⟩
    rw [unique n c m e f he hf]
  · have fixed (k : ℕ) : (syzygyStep kupisch34)^[k] (some (1,2)) = some (1,2) :=
      Function.iterate_fixed (by rfl) k
    have tab (m : ZMod 2 × ℕ) (hm : IsIndec kupisch34 m) :
        (syzygyStep kupisch34)^[2] (some m) = none ∨
        (syzygyStep kupisch34)^[2] (some m) = some (1,2) := by
      obtain ⟨i,l⟩ := m
      have h : l ≤ 4 := hm.2.trans (show kupisch34 i ≤ 4 by unfold kupisch34; split <;> decide)
      have lo : 1 ≤ l := hm.1
      fin_cases i <;> interval_cases l <;> decide
    have stable (k : ℕ) (hk : 2 ≤ k) (m : ZMod 2 × ℕ) :
        InOmegaK kupisch34 k m ↔ m = (1,2) := by
      constructor
      · rintro ⟨x,hx,he⟩
        rw [← Nat.sub_add_cancel hk, Function.iterate_add_apply] at he
        rcases tab x hx with ht | ht
        · rw [ht, noneIt] at he; contradiction
        · rw [ht, fixed] at he; exact (Option.some.inj he).symm
      · rintro rfl
        exact ⟨(1,2),by unfold IsIndec; decide,fixed k⟩
    refine ⟨by unfold IsKupischSeries; decide, ?_, ⟨by unfold HasPdimAtMost; decide,by rfl⟩,
      ⟨(0,2),by unfold IsIndec; decide,by rfl⟩, fun h => ?_, stable⟩
    · intro m hm
      rcases tab m hm with h | h
      · exact Or.inl h
      right
      intro k he
      by_cases hk : 2 ≤ k
      · rw [← Nat.sub_add_cancel hk, Function.iterate_add_apply, h, fixed] at he
        contradiction
      · have ht : (syzygyStep kupisch34)^[2-k+k] (some m) = none := by
          rw [Function.iterate_add_apply, he, noneIt]
        rw [Nat.sub_add_cancel (by omega), h] at ht
        contradiction
    · exact (by decide : (0,1) ≠ ((1,2) : ZMod 2 × ℕ)) ((stable 2 le_rfl _).mp h)
  · let hull : ZMod 5 → ZMod 5 × ℕ := fun i =>
      match i.val with
      | 0 => (0,1)
      | 1 => (0,2)
      | 2 => (1,2)
      | 3 => (1,3)
      | _ => (2,3)
    have bound (i : ZMod 5) : kupisch23321 i ≤ 3 := by fin_cases i <;> decide
    have pd (m : ZMod 5 × ℕ) (hm : IsIndec kupisch23321 m) :
        HasPdimAtMost kupisch23321 3 m := by
      obtain ⟨i,l⟩ := m
      have h : l ≤ 3 := hm.2.trans (bound i)
      have lo : 1 ≤ l := hm.1
      unfold HasPdimAtMost
      fin_cases i <;> interval_cases l <;> decide
    have hu (m : ZMod 5 × ℕ) : IsInjHull kupisch23321 m (hull (socle m)) := by
      unfold IsInjHull
      generalize socle m = s
      have hs : ∀ i, socle (hull i) = i := by unfold hull; decide
      refine ⟨⟨?_,?_⟩,hs s⟩
      · unfold IsIndec hull
        fin_cases s <;> decide
      · rintro ⟨i,l⟩ hm he
        rw [hs] at he
        subst s
        have h : l ≤ 3 := hm.2.trans (bound i)
        have lo : 1 ≤ l := hm.1
        unfold hull
        revert hm
        unfold IsIndec
        fin_cases i <;> interval_cases l <;> decide
    have cos (x y : ZMod 5 × ℕ) (h : IsCosyzygy kupisch23321 x y) :
        x.2 < (hull (socle x)).2 ∧ y = ((hull (socle x)).1, (hull (socle x)).2-x.2) := by
      obtain ⟨e,he,hl,hy⟩ := h
      rw [← unique 5 _ x e _ he (hu x)]
      exact ⟨hl,hy⟩
    refine ⟨by unfold IsKupischSeries; decide,pd,by unfold HasPdimAtMost; decide,?_,
      fun e he => pd e he.1,?_,?_⟩
    · rintro i ⟨y,h⟩
      simp only [IsCosyzygyPow] at h
      rcases h with ⟨d,⟨c,⟨b,⟨a,rfl,ha⟩,hb⟩,hc⟩,hd⟩
      obtain ⟨h₁,rfl⟩ := cos _ _ ha
      obtain ⟨h₂,rfl⟩ := cos _ _ hb
      obtain ⟨h₃,rfl⟩ := cos _ _ hc
      have h₄ := (cos _ _ hd).1
      revert h₁ h₂ h₃ h₄
      unfold hull
      fin_cases i <;> decide
    · intro i j hj m e hm he
      have : j = 0 := by omega
      subst j
      rw [IsCosyzygyPow] at hm
      subst m
      rw [unique 5 _ _ e _ he (hu _)]
      unfold HasPdimAtMost hull
      fin_cases i <;> decide
    · intro hg
      have h := hg 3 1 (by decide) (2,1) (1,2)
        (by rw [IsCosyzygyPow]; exact ⟨(3,kupisch23321 3),rfl,(2,3),hu (3,kupisch23321 3),by decide,rfl⟩) (hu (2,1))
      exact (by unfold HasPdimAtMost; decide : ¬ HasPdimAtMost kupisch23321 1 (1,2)) h
