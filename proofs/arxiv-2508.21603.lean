import OMAStatements.S_arxiv_2508_21603
import Mathlib

/-!
After factoring out (-T 1) it suffices to expand (T 1 + T (-1)) ^ n. By the binomial theorem it is
the sum over j from 0 to n of choose n j times T (n - 2 j). Pairing the terms j and n - j (they have
the same binomial coefficient and opposite exponents) gives choose n j times symmetricPower (n - 2 j)
for 2 j < n, plus the middle term choose n (n/2) when n is even; we treat n = 2 m and n = 2 m + 1.
-/

open LaurentPolynomial OMA.S_arxiv_2508_21603 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_21603.main := by
  intro K _ _ n
  have hL : ∀ n : ℕ, (T 1 + T (-1) : LaurentPolynomial K) ^ n
      = ∑ j ∈ Finset.range (n + 1), (n.choose j : LaurentPolynomial K) * T ((n : ℤ) - 2 * j) := by
    intro n
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [T_pow, T_pow, ← T_add, mul_comm]
    congr 2
    omega
  have hR : ∀ n : ℕ, symmetricPower (K := K) n
      + ∑ k ∈ Finset.range (n / 2), n.choose (k + 1) • symmetricPower (K := K) (n - 2 * (k + 1))
      = ∑ j ∈ Finset.range (n / 2 + 1), n.choose j • symmetricPower (K := K) (n - 2 * j) := by
    intro n
    rw [Finset.sum_range_succ', Nat.choose_zero_right, one_smul, mul_zero, Nat.sub_zero, add_comm]
  have hpair : ∀ n j : ℕ, 2 * j < n → n.choose j • symmetricPower (K := K) (n - 2 * j)
      = (n.choose j : LaurentPolynomial K) * T ((n : ℤ) - 2 * j)
        + (n.choose (n - j) : LaurentPolynomial K) * T ((n : ℤ) - 2 * ((n - j : ℕ) : ℤ)) := by
    intro n j hj
    have h1 : n - 2 * j ≠ 0 := by omega
    rw [symmetricPower, if_neg h1, Nat.choose_symm (by omega), nsmul_eq_mul, mul_add]
    congr 3 <;> omega
  have hmid : ∀ m : ℕ, ((2 * m).choose m : LaurentPolynomial K) * T (((2 * m : ℕ) : ℤ) - 2 * (m : ℤ))
      = (2 * m).choose m • symmetricPower (K := K) (2 * m - 2 * m) := by
    intro m
    rw [Nat.sub_self, symmetricPower, if_pos rfl, nsmul_eq_mul,
      show ((2 * m : ℕ) : ℤ) - 2 * (m : ℤ) = 0 by omega, T_zero]
  have hodd : ∀ (F : ℕ → LaurentPolynomial K) (m : ℕ),
      ∑ j ∈ Finset.range (2 * m + 1 + 1), F j
        = ∑ j ∈ Finset.range (m + 1), (F j + F (2 * m + 1 - j)) := by
    intro F m
    rw [Finset.sum_add_distrib, show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega,
      Finset.sum_range_add F (m + 1) (m + 1),
      ← Finset.sum_range_reflect (fun j => F (2 * m + 1 - j)) (m + 1)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    show F (m + 1 + j) = F (2 * m + 1 - (m + 1 - 1 - j))
    congr 1
    omega
  have heven : ∀ (F : ℕ → LaurentPolynomial K) (m : ℕ),
      ∑ j ∈ Finset.range (2 * m + 1), F j
        = ∑ j ∈ Finset.range m, (F j + F (2 * m - j)) + F m := by
    intro F m
    rw [Finset.sum_add_distrib, show 2 * m + 1 = m + (m + 1) by omega,
      Finset.sum_range_add F m (m + 1), Finset.sum_range_succ',
      ← Finset.sum_range_reflect (fun j => F (2 * m - j)) m, add_zero, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    show F (m + (j + 1)) = F (2 * m - (m - 1 - j))
    congr 1
    omega
  have hS : (T 1 + T (-1) : LaurentPolynomial K) ^ n = symmetricPower n
      + ∑ k ∈ Finset.range (n / 2), n.choose (k + 1) • symmetricPower (n - 2 * (k + 1)) := by
    rw [hR, hL]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [show 2 * m / 2 = m by omega, Finset.sum_range_succ _ m]
      refine (heven _ m).trans ?_
      congr 1
      · exact Finset.sum_congr rfl fun j hj =>
          (hpair (2 * m) j (by have := Finset.mem_range.mp hj; omega)).symm
      · exact hmid m
    · rw [show (2 * m + 1) / 2 = m by omega]
      exact (hodd _ m).trans (Finset.sum_congr rfl fun j hj =>
        (hpair (2 * m + 1) j (by have := Finset.mem_range.mp hj; omega)).symm)
  simp only [v, q]
  rw [hS, add_mul, Finset.sum_mul]
  simp only [smul_mul_assoc]
