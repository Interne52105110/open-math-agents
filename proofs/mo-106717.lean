import OMAStatements.S_mo_106717
import Mathlib

/-!
Split off the endpoints of the strip sum. In the polygon sum a rotation
removes the first column and adds the last row. Skew symmetry and the
two row sums cancel this change against the point measures. For a convex
polygon only consecutive entries contribute.
-/

open OMA.S_mo_106717 OMA.S_mo_106717.NGonBoundaryData in
theorem OMA.solution : type_of% @OMA.S_mo_106717.main := by
  have four : ∀ c : LocalCrossing,
      c.fourShiftSum = c.s * (c.aL + c.aR) * (c.bB + c.bT) := by
    intro c
    simp [LocalCrossing.fourShiftSum, LocalCrossing.shift4]
    ring
  have sf (n : ℕ) (f : Fin n → ℤ) : sumFin n f = ∑ i, f i := by
    induction n with
    | zero => simp [sumFin]
    | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc f]; rfl
  have step (n : ℕ) (hn : 2 ≤ n) (D : NGonBoundaryData n) (hd : D.Valid (by omega))
      (r : Fin n) : D.sarkarMaslov4 (by omega) (cycNext n (by omega) r) =
        D.sarkarMaslov4 (by omega) r := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
    have hp : 0 < m + 2 := by omega
    let s := cycNext (m+2) hp r
    let u (a : Fin m) := cycAdd (m+2) hp r (a.val + 2)
    have shift (k : ℕ) : cycAdd (m+2) hp s k = cycAdd (m+2) hp r (k+1) := by
      apply Fin.ext
      change ((r.val + 1) % (m+2) + k) % (m+2) = _
      rw [Nat.mod_add_mod, show r.val + 1 + k = r.val + (k+1) by omega]
      rfl
    have back : cycAdd (m+2) hp s (m+1) = r := by
      rw [shift]
      exact Fin.ext ((Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt r.isLt))
    have row (x : Fin (m+2)) :
        D.pair4 x r + (D.pair4 x s + ∑ a, D.pair4 x (u a)) =
        D.muPt4 (cycPrev (m+2) hp x) - D.muPt4 x := by
      rw [← hd.2, sf, ← Equiv.sum_comp (Equiv.addLeft r) (D.pair4 x),
        Fin.sum_univ_succ, Fin.sum_univ_succ, show Equiv.addLeft r 0 = r from add_zero r]
      rfl
    have old : D.orderedPairSum4 hp r =
        -(∑ a, D.pair4 s (u a)) +
        ∑ a : Fin m, ∑ b : Fin m, if a.val < b.val then D.pair4 (u b) (u a) else 0 := by
      unfold orderedPairSum4
      rw [show m + 2 - 1 = m + 1 from rfl]
      simp only [sf, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        Nat.not_lt_zero, Nat.succ_pos, Nat.succ_lt_succ_iff,
        if_false, if_true, zero_add]
      congr 1
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => hd.1 (u a) s
    have new : D.orderedPairSum4 hp s =
        (∑ a : Fin m, ∑ b : Fin m, if a.val < b.val then D.pair4 (u b) (u a) else 0) +
        ∑ a, D.pair4 r (u a) := by
      unfold orderedPairSum4
      rw [show m + 2 - 1 = m + 1 from rfl]
      have hh (i : Fin m) : ¬ m < i.val := by omega
      simp only [sf, Fin.sum_univ_castSucc, Fin.val_castSucc,
        Fin.val_last, hh, Fin.isLt, lt_self_iff_false, if_true, if_false,
        Finset.sum_const_zero, add_zero, shift, Finset.sum_add_distrib]
      rw [← shift (m+1), back]
    have hr := row r
    have hs := row s
    have prev : cycPrev (m+2) hp s = r := back
    rw [prev] at hs
    change D.sarkarMaslov4 hp s = _
    unfold sarkarMaslov4
    rw [old, new, prev]
    linarith only [hr, hs, hd.1 r r, hd.1 r s, hd.1 s s]
  have same (n : ℕ) (hn : 2 ≤ n) (D : NGonBoundaryData n) (hd : D.Valid (by omega))
      (r t : Fin n) : D.sarkarMaslov4 (by omega) r = D.sarkarMaslov4 (by omega) t := by
    have hp : 0 < n := by omega
    have hz (x : Fin n) : D.sarkarMaslov4 hp x = D.sarkarMaslov4 hp ⟨0,hp⟩ := by
      obtain ⟨k,hk⟩ := x
      induction k with
      | zero => rfl
      | succ k ih =>
        have e : cycNext n hp ⟨k,by omega⟩ = ⟨k+1,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
        rw [← e, step n hn D hd, ih]
    exact (hz r).trans (hz t).symm
  refine ⟨⟨four, ?_, ?_, ?_⟩, ?_, ⟨step, same, ?_, ?_⟩, ?_⟩
  · intro c
    rw [four, four]
    simp only [LocalCrossing.swap]
    ring
  · intro s a b
    rw [four]
    ring
  · intro s hs
    rcases hs with rfl | rfl <;> decide
  · intro m hm D
    let v (k : ℕ) (hk : k < m + 2) := D.mTop ⟨k,hk⟩ + D.mBot ⟨k,hk⟩
    have part (k : ℕ) (hk : k < m) :
        sumFin (k+1) (fun i => (D.crossingAt ⟨i.val,by omega⟩).fourShiftSum) =
        v 0 (by omega) + v 1 (by omega) - 2 * v (k+1) (by omega) := by
      induction k with
      | zero =>
        simp [sumFin, four, StripDomain.crossingAt, v, show 0 ≠ m by omega]
        ring
      | succ k ih =>
        rw [sumFin, ih (by omega), four]
        simp [StripDomain.crossingAt, v, show k+1 ≠ m by omega]
        ring
    obtain ⟨k,hk⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
    have h := part k (by omega)
    subst m
    unfold StripDomain.chainPairing4
    rw [sumFin, h, four]
    simp [StripDomain.pointMeasure4, StripDomain.crossingAt, v]
    ring
  · intro n hn D hd
    rw [sf, Finset.sum_congr rfl (fun i _ => same n hn D hd i ⟨0,by omega⟩)]
    simp
  · intro D
    simp [sarkarMaslov4, orderedPairSum4, sf, cycPrev, cycAdd]
  · refine ⟨?_, ?_, by decide, ?_⟩
    · intro n
      simp [PolygonDomain.lipshitzEuler4, sarkarEuler4]
    · intro a b ha hb
      unfold PolygonDomain.lipshitzEuler4
      dsimp
      omega
    intro n hn
    by_cases h2 : n = 2
    · subst n
      simp [Valid, convexNGonData, sf, sarkarMaslov4, orderedPairSum4, sarkarEuler4]
    have hp : 0 < n := by omega
    let D := convexNGonData n hn
    let f := cycNext n hp
    let g := cycPrev n hp
    have fg (i : Fin n) : f (g i) = i := by
      apply Fin.ext
      change ((i.val + (n-1)) % n + 1) % n = i.val
      rw [Nat.mod_add_mod, show i.val + (n-1) + 1 = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have gf (i : Fin n) : g (f i) = i := by
      apply Fin.ext
      change ((i.val + 1) % n + (n-1)) % n = i.val
      rw [Nat.mod_add_mod, show i.val + 1 + (n-1) = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have neq (i : Fin n) : f i ≠ g i := by
      intro e
      have h := congrArg Fin.val e
      change (i.val + 1) % n = (i.val + (n-1)) % n at h
      by_cases hi : i.val = 0
      · rw [hi, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : n-1 < n)] at h
        omega
      rw [show i.val + (n-1) = i.val-1+n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.val-1 < n)] at h
      by_cases hj : i.val+1 < n
      · rw [Nat.mod_eq_of_lt hj] at h
        omega
      rw [show i.val+1 = n by omega, Nat.mod_self] at h
      omega
    have pair (i j : Fin n) : D.pair4 i j =
        (if j = f i then (1:ℤ) else 0) - (if i = f j then 1 else 0) := by
      change (if n = 2 then (0:ℤ) else if i = f j then -1 else if j = f i then 1 else 0) = _
      by_cases e : i = f j
      · have ne : j ≠ f i := fun h => neq i (by rw [← h, e, gf])
        simp [h2, e, show j ≠ f (f j) by rw [← e]; exact ne]
      simp [h2,e]
    have valid : D.Valid hp := by
      constructor
      · intro i j
        rw [pair, pair, neg_sub]
      · intro i
        have iff (j : Fin n) : i = f j ↔ j = g i :=
          ⟨fun h => by rw [h,gf], fun h => by rw [h,fg]⟩
        rw [sf]
        simp only [pair, iff, Finset.sum_sub_distrib]
        simp [D, convexNGonData]
    refine ⟨valid, ?_⟩
    intro r
    rw [same n hn D valid r ⟨0,hp⟩]
    have val (a : Fin (n-1)) : (cycAdd n hp ⟨0,hp⟩ (a.val+1)).val = a.val+1 := by
      simp [cycAdd, Nat.mod_eq_of_lt (show a.val+1 < n by omega)]
    have nx (i j : Fin n) (hj : 0 < j.val) : j = f i ↔ j.val = i.val+1 := by
      rw [Fin.ext_iff]
      change j.val = (i.val+1) % n ↔ _
      by_cases h : i.val+1 < n
      · rw [Nat.mod_eq_of_lt h]
      rw [show i.val+1 = n by omega, Nat.mod_self]
      omega
    have term (a b : Fin (n-1)) :
        (if a.val < b.val then D.pair4 (cycAdd n hp ⟨0,hp⟩ (b.val+1))
          (cycAdd n hp ⟨0,hp⟩ (a.val+1)) else 0) =
        if a.val+1 = b.val then -1 else 0 := by
      have q (i : Fin n) (j : Fin (n-1)) := nx i (cycAdd n hp ⟨0,hp⟩ (j.val+1)) (by rw [val]; omega)
      simp only [pair, q, val]
      split_ifs <;> omega
    have total (m : ℕ) : (∑ b : Fin (m+1), ∑ a : Fin (m+1),
        if a.val+1 = b.val then (-1:ℤ) else 0) = -(m:ℤ) := by
      rw [Fin.sum_univ_succ]
      have e (a : Fin (m+1)) (b : Fin m) : a.val+1 = b.val+1 ↔ a = b.castSucc := by
        rw [Fin.ext_iff, Fin.val_castSucc, Nat.add_right_cancel_iff]
      simp only [Fin.val_succ, e]
      simp
    have ord : D.orderedPairSum4 hp ⟨0,hp⟩ = -((n-2:ℕ):ℤ) := by
      unfold orderedPairSum4
      simp only [sf,term]
      rw [Finset.sum_comm]
      have ht := total (n-2)
      rw [show n-2+1 = n-1 by omega] at ht
      exact ht
    change D.sarkarMaslov4 hp ⟨0,hp⟩ = _
    rw [sarkarMaslov4, ord]
    simp only [D, convexNGonData, sarkarEuler4]
    omega
