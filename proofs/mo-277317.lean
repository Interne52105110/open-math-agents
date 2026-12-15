import OMAStatements.S_mo_277317
import Mathlib

/-!
Pair the endpoints of each convolution square and recurse on the interior.
Powers of two avoid the two indicated intervals after reversing the indices.
The same gaps survive convolution because two positive supported indices
already exceed the upper endpoint.
-/

open OMA.S_mo_277317 in
theorem OMA.solution : type_of% @OMA.S_mo_277317.main := by
  have square (R : CommRingF2) (k : Nat) (p : Nat → R.Carrier) :
      polyMul R p p (2*k+1) = R.zero ∧ polyMul R p p (2*k) = R.mul (p k) (p k) := by
    have shift (F : Nat → R.Carrier) (n : Nat) :
        sumUpToR R F (n+1) = R.add (F 0) (sumUpToR R (fun i => F (i+1)) n) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [sumUpToR, ih, R.add_assoc, sumUpToR]
    have peel (q : Nat → R.Carrier) (n : Nat) :
        polyMul R q q (n+2) = polyMul R (fun i => q (i+1)) (fun i => q (i+1)) n := by
      unfold polyMul
      rw [sumUpToR, shift, Nat.sub_zero, Nat.sub_self, R.add_assoc,
        R.add_comm _ (R.mul (q (n+2)) (q 0)), ← R.add_assoc, R.mul_comm (q 0),
        R.add_self, R.zero_add]
      have eq (m : Nat) (hm : m ≤ n) :
          sumUpToR R (fun i => R.mul (q (i+1)) (q (n+2-(i+1)))) m =
          sumUpToR R (fun i => R.mul (q (i+1)) (q (n-i+1))) m := by
        induction m with
        | zero => simp [sumUpToR]
        | succ m ih =>
          rw [sumUpToR, sumUpToR, ih (by omega), show n+2-(m+1+1) = n-(m+1)+1 by omega]
      exact eq n le_rfl
    induction k generalizing p with
    | zero =>
      change R.add (R.mul (p 0) (p 1)) (R.mul (p 1) (p 0)) = R.zero ∧ _
      rw [R.mul_comm, R.add_self]
      exact ⟨rfl, rfl⟩
    | succ k ih =>
      rw [show 2*(k+1)+1 = 2*k+1+2 by omega, show 2*(k+1) = 2*k+2 by omega,
        peel, peel]
      exact ih _
  have support (R : CommRingF2) (xs : List R.Carrier) (d : Nat) (h : ¬ IsPow2 d) :
      moorePoly R xs d = R.zero := by
    induction xs generalizing d with
    | nil => exact if_neg (fun e => h ⟨0, e⟩)
    | cons a xs ih =>
      simp only [moorePoly, polyAdd, polyScale, ih d h, R.mul_comm a, R.zero_mul, R.add_zero]
      rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul, (square R k _).2, ih k, R.zero_mul]
        rintro ⟨j, rfl⟩
        exact h ⟨j+1, by rw [hk, pow_succ]; omega⟩
      · rw [hk]
        exact (square R k _).1
  have gap (r d : Nat) (lo : 2^r < d) (hi : d < 2^(r+1)) : ¬ IsPow2 d := by
    rintro ⟨j, rfl⟩
    by_cases hj : j ≤ r
    · exact lo.not_ge (Nat.pow_le_pow_right (by decide) hj)
    · exact hi.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
  have block (R : CommRingF2) (r : Nat) (xs : List R.Carrier) (hx : xs.length = r+1)
      (i : Nat) (hi : 0 < i)
      (hg : i < 2^r ∨ (2 ≤ r ∧ 2^r < i ∧ i < 2^r + 2^(r-1))) :
      swBlock R xs i = R.zero := by
    unfold swBlock
    rw [hx]
    apply support
    rcases hg with h | ⟨hr, h, h'⟩
    · apply gap r <;> rw [pow_succ] <;> omega
    · have hp : 2^r = 2^(r-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      apply gap (r-1)
      · rw [pow_succ]; omega
      · rw [Nat.sub_add_cancel (by omega), pow_succ 2 r]; omega
  refine ⟨fun R p k => square R k p, support, fun R r xs hx =>
    ⟨fun i hi h => block R r xs hx i hi (.inl h),
     fun hr i h h' => block R r xs hx i (lt_trans (by positivity) h) (.inr ⟨hr,h,h'⟩)⟩, ?_⟩
  intro R r hr blocks hb i hl hu
  have hp : 2^(r-1) ≤ 2^r := Nat.pow_le_pow_right (by decide) (by omega)
  have vanish (j : Nat) (hj : 0 < j) (hne : j ≠ 2^r) (hu' : j < 2^r + 2^(r-1)) :
      whitneyProd R (blocks.map (swBlock R)) j = R.zero := by
    induction blocks generalizing j with
    | nil => exact if_neg (by omega)
    | cons x xs ih =>
      rw [List.map_cons, whitneyProd, polyMul]
      have term (k : Nat) (hk : k ≤ j) :
          R.mul (swBlock R x k) (whitneyProd R (xs.map (swBlock R)) (j-k)) = R.zero := by
        by_cases h : k = 0 ∨ k = 2^r
        · rw [ih (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (j-k) (by omega)
            (by omega) (by omega), R.mul_comm, R.zero_mul]
        · rw [block R r x (hb x (by simp)) k (by omega) (by omega), R.zero_mul]
      suffices ∀ m ≤ j, sumUpToR R (fun k => R.mul (swBlock R x k)
          (whitneyProd R (xs.map (swBlock R)) (j-k))) m = R.zero from this j le_rfl
      intro m hm
      induction m with
      | zero => exact term 0 (by omega)
      | succ m ih' => rw [sumUpToR, ih' (by omega), term _ hm, R.add_zero]
  have hz := vanish i (by omega) (by omega) hu
  exact ⟨hz, fun _ _ _ inj h _ he => inj _ _ (he.trans (hz.trans h.symm))⟩
