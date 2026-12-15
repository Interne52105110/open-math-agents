import OMAStatements.S_mo_194924
import Mathlib

/-!
Write signature as a sum of signs, using multiplicativity of sign on tensor
entries. Coordinate vectors recover the entries of the bilinear pairing.
-/

open OMA.S_mo_194924 in
theorem OMA.solution : type_of% @OMA.S_mo_194924.main := by
  let s (x : ℤ) := (if 0 < x then (1 : ℤ) else 0) - (if x < 0 then 1 else 0)
  have cons (x : ℤ) (xs : List ℤ) : signature (x :: xs) = s x + signature xs := by
    simp only [signature, posCount, negCount, Nat.cast_add, s]
    split_ifs <;> omega
  have nil : signature [] = 0 := rfl
  have app (xs ys : List ℤ) : signature (xs ++ ys) = signature xs + signature ys := by
    induction xs with
    | nil => simp [nil]
    | cons x xs ih => rw [List.cons_append, cons, cons, ih, add_assoc]
  have cancel (xs : List ℤ) : signature (xs ++ negForm xs) = 0 := by
    have neg : signature (negForm xs) = -signature xs := by
      induction xs with
      | nil => simp [negForm, nil]
      | cons x xs ih =>
        change signature (-x :: negForm xs) = _
        rw [cons, cons, ih]
        unfold s
        split_ifs <;> omega
    rw [app, neg, add_neg_cancel]
  have scale (x : ℤ) (ys : List ℤ) :
      signature (ys.map (fun y => x * y)) = s x * signature ys := by
    induction ys with
    | nil => simp [nil]
    | cons y ys ih =>
      have e : s (x*y) = s x * s y := by
        unfold s
        rcases lt_trichotomy x 0 with hx | hx | hx <;>
          rcases lt_trichotomy y 0 with hy | hy | hy
        · simp [hx, hy, hx.not_gt, hy.not_gt, mul_pos_of_neg_of_neg hx hy,
            (mul_pos_of_neg_of_neg hx hy).not_gt]
        · simp [hy]
        · simp [hx, hy, hx.not_gt, hy.not_gt, mul_neg_of_neg_of_pos hx hy,
            (mul_neg_of_neg_of_pos hx hy).not_gt]
        · simp [hx]
        · simp [hx]
        · simp [hx]
        · simp [hx, hy, hx.not_gt, hy.not_gt, mul_neg_of_pos_of_neg hx hy,
            (mul_neg_of_pos_of_neg hx hy).not_gt]
        · simp [hy]
        · simp [hx, hy, hx.not_gt, hy.not_gt, mul_pos hx hy, (mul_pos hx hy).not_gt]
      rw [List.map_cons, cons, cons, ih, e, mul_add]
  have tensor (xs ys : List ℤ) : signature (tensorForm xs ys) = signature xs * signature ys := by
    induction xs with
    | nil => simp [tensorForm, nil]
    | cons x xs ih => rw [tensorForm, app, scale, ih, cons, add_mul]
  have sums {n : ℕ} (f : Fin n → ℤ) : sumFin f = ∑ i, f i := by
    induction n with
    | zero => simp [sumFin]
    | succ n ih =>
      exact (congrArg (· + f (Fin.last n)) (ih (fun i => f i.castSucc))).trans
        (Fin.sum_univ_castSucc f).symm
  refine ⟨?_, fun xs ys => ⟨app xs ys, cancel xs, tensor xs ys⟩, ?_, ?_⟩
  · intros
    unfold hirzebruchL3 hirzebruchL2 hirzebruchL1
    exact ⟨rfl, by ring, by ring⟩
  · intro m n c d h i j
    specialize h (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0)
    simpa [kroneckerProd, sums, mul_ite, ite_mul] using h
  · intro m n l r p f g o hl hr hp
    have e (i : Fin m) (j : Fin n) : p i j = l i * r j := by
      rw [hp, app, cancel, add_zero, tensor, hl, hr]
    refine ⟨?_, e⟩
    intro a b
    simp only [kroneckerProd, kronecker, sums, e]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
