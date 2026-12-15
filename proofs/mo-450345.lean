import OMAStatements.S_mo_450345
import Mathlib

/-!
A symmetric sequence vanishing in nonnegative degrees is zero. Descend from
the support bound and apply this argument to the difference of two candidates.
-/

open OMA.S_mo_450345 in
theorem OMA.solution : type_of% @OMA.S_mo_450345.main := by
  have vanish (f : Laurent) (h : isBarInv f) (hn : isNegDeg f) : f = lZero := by
    funext k
    by_cases hk : 0 ≤ k
    · exact hn k hk
    · exact (congrFun h k).symm.trans (hn (-k) (by omega))
  have descend (M : (ℕ → Laurent) → ℕ → Laurent) (n : ℕ) (x : ℕ → Laurent)
      (hm : isUpperTriBar M) (hx : M x = x) (ht : ∀ j, n ≤ j → x j = lZero)
      (hn : ∀ j, isNegDeg (x j)) : ∀ j, x j = lZero := by
    induction n with
    | zero => exact fun j => ht j (Nat.zero_le _)
    | succ n ih =>
      apply ih
      intro j hj
      refine vanish _ ?_ (hn j)
      exact (hm.2 x j (fun i hi => ht i (by omega))).symm.trans (congrFun hx j)
  have one : lBar lOne = lOne := by
    funext k
    simp [lBar, lOne]
  have neg : isNegDeg (lShift (-1) lOne) := by
    intro k hk
    exact if_neg (show k - (-1) ≠ 0 by omega)
  have fixed : barSL2 (lShift (-1) lOne, lOne) = (lShift (-1) lOne, lOne) := by
    refine Prod.ext ?_ one
    funext k
    simp only [barSL2, one, lSub, lAdd, lNeg, lShift, lBar, lOne]
    split_ifs <;> omega
  refine ⟨⟨?_, fun _ _ => rfl, fun _ => rfl, one, ?_, fun _ _ => rfl,
    ?_, ?_, ?_, vanish⟩, descend, ?_, ?_, ?_, fixed, neg, ?_⟩
  · intro f
    funext k
    simp [lBar]
  · intro d f
    funext k
    unfold lBar lShift
    congr 1
    omega
  · intro f g hf hg k hk
    simp [lAdd, hf k hk, hg k hk]
  · intro f hf k hk
    simp [lNeg, hf k hk]
  · intro d f hd hf k hk
    exact hf (k - d) (by omega)
  · intro M i b c hm hb hc j
    have e : M (vSub b c) = vSub b c := by rw [hm.1, hb.1, hc.1]
    have top (k : ℕ) (hk : i ≤ k) : vSub b c k = lZero := by
      funext t
      rcases hk.eq_or_lt with rfl | lt
      · simp [vSub, lSub, lAdd, lNeg, lZero, hb.2.1, hc.2.1]
      · simp [vSub, lSub, lAdd, lNeg, lZero, hb.2.2.1 k lt, hc.2.2.1 k lt]
    have low (k : ℕ) : isNegDeg (vSub b c k) := by
      intro t ht
      rcases lt_or_ge k i with h | h
      · simp [vSub, lSub, lAdd, lNeg, hb.2.2.2 k h t ht, hc.2.2.2 k h t ht]
      · rw [top k h]
        rfl
    funext t
    have h := congrFun (descend M i _ hm e top low j) t
    change b j t + -c j t = 0 at h
    omega
  · intro x
    apply Prod.ext
    · funext k
      simp only [barSL2, lAdd, lSub, lNeg, lBar, lShift, neg_neg]
      rw [show -(-k - -1) = k - 1 by omega, show -(-k - 1) = k - -1 by omega]
      ring
    · funext k
      simp [barSL2, lBar]
  · refine Prod.ext ?_ rfl
    funext k
    simp [barSL2, one, lSub, lAdd, lShift, lNeg, lBar, lZero]
  · intro p hp h
    have e : lSub p (lShift (-1) lOne) = lZero := by
      apply vanish
      · funext k
        have u := congrFun (congrArg Prod.fst h) k
        have v := congrFun (congrArg Prod.fst fixed) k
        simp only [barSL2, lSub, lAdd, lNeg, lBar] at u v ⊢
        omega
      · intro k hk
        simp [lSub, lAdd, lNeg, hp k hk, neg k hk]
    funext k
    have u := congrFun e k
    change p k + -lShift (-1) lOne k = 0 at u
    omega
