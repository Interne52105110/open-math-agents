import OMAStatements.S_mo_302596
import Mathlib

/-!
Factor the denominator and absolute numerator over the same finite set.
The negative valuation gives their quotient in reverse order.
-/

theorem OMA.solution : type_of% @OMA.S_mo_302596.main := by
  intro x hx
  let S := x.num.natAbs.primeFactors ∪ x.den.primeFactors
  have hn := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
  have hd := x.den_ne_zero
  have fac (n : ℕ) (h : n ≠ 0) (hs : n.primeFactors ⊆ S) :
      ∏ p ∈ S, (p : ℝ) ^ n.factorization p = (n : ℝ) := by
    rw [← Finset.prod_subset hs (f := fun p : ℕ => (p : ℝ) ^ n.factorization p) (by
      intro p _ hp
      have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      rw [hz, pow_zero])]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization h).symm
  have val : ∏ p ∈ S, (p : ℝ) ^ (-padicValRat p x) =
      (x.den : ℝ) / (x.num.natAbs : ℝ) := by
    calc
      _ = ∏ p ∈ S, (p : ℝ) ^ x.den.factorization p /
          (p : ℝ) ^ x.num.natAbs.factorization p := by
        apply Finset.prod_congr rfl
        intro p hp
        have h : p.Prime := (Finset.mem_union.mp hp).elim
          Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
        rw [padicValRat_def, neg_sub, zpow_sub₀ (by exact_mod_cast h.ne_zero : (p : ℝ) ≠ 0),
          zpow_natCast, zpow_natCast, Nat.factorization_def _ h, Nat.factorization_def _ h]
        rfl
      _ = _ := by
        rw [Finset.prod_div_distrib, fac _ hd Finset.subset_union_right,
          fac _ hn Finset.subset_union_left]
  have ha : |(x.num : ℝ)| = (x.num.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
  have hnum : (x.num.natAbs : ℝ) ≠ 0 := by exact_mod_cast hn
  have hden : (x.den : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [val, Rat.cast_def, abs_div, ha, abs_of_nonneg (Nat.cast_nonneg x.den : (0 : ℝ) ≤ x.den),
    div_mul_div_cancel₀ hden, div_self hnum]
