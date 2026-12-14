import OMAStatements.S_mo_273939
import Mathlib

/-!
At each prime power psi retains the last two terms of the geometric sum. The omitted terms have positive sum exactly when the exponent exceeds one.
-/

open OMA.S_mo_273939 ArithmeticFunction Finset in
theorem OMA.solution : type_of% @OMA.S_mo_273939.main := by
  have pos {n p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p := by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  have cmp (p k : ℕ) (hk : 0 < k) :
      p ^ (k - 1) * (p + 1) ≤ ∑ i ∈ range (k + 1), p ^ i ∧
      (p ^ (k - 1) * (p + 1) = ∑ i ∈ range (k + 1), p ^ i ↔ k ≤ 1) := by
    obtain _ | k := k
    · omega
    rw [sum_range_succ, sum_range_succ, Nat.add_sub_cancel, pow_succ, mul_add, mul_one]
    cases k with
    | zero => simp [add_comm]
    | succ k =>
      have h : 0 < ∑ i ∈ range (k + 1), p ^ i := by
        rw [sum_range_succ']
        simp
      omega
  have main (n : ℕ) (hn : n ≠ 0) :
      dedekindPsi n ≤ sigma 1 n ∧ (dedekindPsi n = sigma 1 n ↔ Squarefree n) := by
    unfold dedekindPsi
    rw [if_neg hn, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
      Nat.squarefree_iff_factorization_le_one hn]
    simp only [mul_one]
    refine ⟨prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (cmp p _ (pos hp)).1), ?_⟩
    constructor
    · intro he p
      by_contra ht
      have hp : p ∈ n.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        omega
      apply he.not_lt
      refine prod_lt_prod ?_ (fun q hq => (cmp q _ (pos hq)).1)
        ⟨p, hp, (cmp p _ (pos hp)).1.lt_of_ne (mt (cmp p _ (pos hp)).2.mp ht)⟩
      intro q hq
      have := (Nat.prime_of_mem_primeFactors hq).pos
      positivity
    · intro h
      exact prod_congr rfl fun p hp => (cmp p _ (pos hp)).2.mpr (h p)
  refine ⟨?_, ?_, fun n hn => (main n hn).2⟩
  · intro n hn
    have e : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
    unfold dedekindPsi
    rw [if_neg hn, Nat.cast_prod, e, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have h : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    push_cast
    conv_rhs => lhs; rw [← Nat.sub_add_cancel (pos hp), pow_succ]
    rw [mul_assoc, mul_add (p : ℚ) 1, mul_one, mul_inv_cancel₀ h]
  · intro n
    by_cases hn : n = 0
    · simp [hn, dedekindPsi]
    exact (main n hn).1
