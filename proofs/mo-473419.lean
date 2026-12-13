import OMAStatements.S_mo_473419
import Mathlib

/-!
Split signs of sums into products. After reducing each sign to a unit or its negative, expand in the associative ring.
-/

open OMA.S_mo_473419 in
theorem OMA.solution : type_of% @OMA.S_mo_473419.main := by
  intro k A _ _ _ h2 P d hd
  have add (i j : ℤ) : koszulSign (i+j) = koszulSign i * koszulSign j := by
    unfold koszulSign
    split_ifs <;> omega
  have sign (i : ℤ) : koszulSign i = 1 ∨ koszulSign i = -1 := by
    unfold koszulSign
    split <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n a b
    unfold gradedComm
    rw [mul_comm n m]
    rcases sign (m*n) with h | h <;> simp only [h, Int.cast_one, Int.cast_neg] <;> noncomm_ring
  · intro m n p a b c
    simp only [gradedComm, mul_add, add, mul_comm n m, mul_comm p m, mul_comm p n]
    rcases sign (m*n) with h | h <;> rcases sign (m*p) with g | g <;>
      rcases sign (n*p) with t | t <;>
      simp only [h, g, t, Int.cast_mul, Int.cast_neg, Int.cast_one] <;> noncomm_ring
  · intro m n a b ha hb
    have ds (i : ℤ) (x : A) : d ((koszulSign i : A) * x) = (koszulSign i : A) * d x := by
      rcases sign i with h | h <;> simp [h]
    unfold gradedComm
    rw [map_sub, ds, hd m a b ha, hd n b a hb, add_mul, one_mul, mul_add m n 1,
      mul_one, add, add]
    rcases sign (m*n) with h | h <;> rcases sign m with g | g <;>
      rcases sign n with t | t <;>
      simp only [h, g, t, Int.cast_mul, Int.cast_neg, Int.cast_one] <;> noncomm_ring
  · intro x
    have e : gradedComm 1 1 x x = (2 : A) * (x*x) := by
      norm_num [gradedComm, koszulSign, two_mul]
    refine ⟨e, ?_⟩
    rw [e, two_mul, ← two_smul k, inv_smul_smul₀ h2]
