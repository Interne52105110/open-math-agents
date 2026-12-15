import OMAStatements.S_mo_404857
import Mathlib

/-!
Use a least differing coordinate for lexicographic order and evaluate
list operations by induction. Splitting the exponential in half yields
a quadratic lower bound that eventually beats any fixed linear function.
-/

open OMA.S_mo_404857 in
theorem OMA.solution : type_of% @OMA.S_mo_404857.main := by
  have lc : ∀ {n} (a b : Monom n), monomCoprime a b ↔ monomLcm a b = monomAdd a b := by
    intro n a b
    unfold monomCoprime monomLcm monomAdd
    rw [funext_iff]
    exact forall_congr' fun i => by omega
  have grow : ∀ n : ℕ, n < 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a b c
    refine ⟨?_, ?_, ?_, ?_, lc a b⟩
    · rintro ⟨i,h,_⟩
      exact h.false
    · rintro ⟨i,hi,ei⟩ ⟨j,hj,ej⟩
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact ⟨i, hi.trans_eq (ej i h), fun k hk => (ei k hk).trans (ej k (hk.trans h))⟩
      · obtain rfl := Fin.ext h
        exact ⟨i, hi.trans hj, fun k hk => (ei k hk).trans (ej k hk)⟩
      · exact ⟨j, (ei j h).trans_lt hj, fun k hk => (ei k (hk.trans h)).trans (ej k hk)⟩
    · classical
      by_cases h : a = b
      · exact Or.inr (Or.inl h)
      have ex : ∃ i, a i ≠ b i := Function.ne_iff.mp h
      let S := Finset.univ.filter (fun i => a i ≠ b i)
      have hs : S.Nonempty := by
        obtain ⟨j,hj⟩ := ex
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      let i := S.min' hs
      have ne : a i ≠ b i := (Finset.mem_filter.mp (Finset.min'_mem S hs)).2
      have eq : ∀ j : Fin n, j.val < i.val → a j = b j := by
        intro j hj
        by_contra hn
        exact (not_le_of_gt (show j < i from hj))
          (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
      exact ne.lt_or_gt.imp (fun t => ⟨i,t,eq⟩)
        (fun t => Or.inr ⟨i,t,fun j hj => (eq j hj).symm⟩)
    · rintro ⟨i,h,e⟩
      exact ⟨i,Nat.add_lt_add_right h _,fun j hj => congrArg (· + c j) (e j hj)⟩
  · have mon : ∀ {n} (a b : Monom n) x,
        evalMonom (monomAdd a b) x = evalMonom a x * evalMonom b x := by
      intro n
      induction n with
      | zero => intros; simp [evalMonom]
      | succ n ih =>
        intro a b x
        simp only [evalMonom, monomAdd, pow_add]
        have e := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => x i.succ)
        unfold monomAdd at e
        rw [e]
        ring
    intro n a b f g x h
    have app : ∀ p q : SPoly n, evalSPoly (p++q) x = evalSPoly p x + evalSPoly q x := by
      intro p q
      induction p with
      | nil => simp [evalSPoly]
      | cons t p ih => cases t; simp [evalSPoly, ih, add_assoc]
    have neg : ∀ p : SPoly n, evalSPoly (spNeg p) x = -evalSPoly p x := by
      intro p
      unfold spNeg
      induction p with
      | nil => simp [evalSPoly]
      | cons t p ih => cases t; simp [evalSPoly, ih, add_comm]
    have mul : ∀ m (p : SPoly n), evalSPoly (spMulMonom m p) x =
        evalMonom m x * evalSPoly p x := by
      intro m p
      unfold spMulMonom
      induction p with
      | nil => simp [evalSPoly]
      | cons t p ih => cases t; simp only [List.map_cons, evalSPoly, mon, ih]; ring
    have e : monomSub (monomAdd a b) a = b := by
      funext i
      exact Nat.add_sub_cancel_left _ _
    have t : monomSub (monomAdd a b) b = a := by
      funext i
      exact Nat.add_sub_cancel _ _
    unfold sPoly
    rw [app, neg, mul, mul, (lc a b).mp h, e, t]
    simp only [evalSPoly]
    ring
  · intro d n hd _
    exact ⟨(grow n).trans_le (Nat.pow_le_pow_left hd n),
      Nat.pow_lt_pow_right (by omega : 1 < d) (grow n)⟩
  · intro d k hd _
    refine ⟨4*k, fun n hn => ?_⟩
    unfold bezoutBound mayrMeyerBound
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by omega : 1 < d)
    have h := grow (n/2)
    have e : n*k < 2^(n/2)*2^(n/2) := by
      have t := Nat.mul_le_mul (show n ≤ 2*(n/2+1) by omega)
        (show 2*k ≤ n/2 by omega)
      have u := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
      nlinarith only [t, u, Nat.zero_le (n/2)]
    rw [← pow_add] at e
    exact e.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
