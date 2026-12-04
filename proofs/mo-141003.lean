import OMAStatements.S_mo_141003
import Mathlib

/-!
The sum is the value at `d` of the Dirichlet product of `r ↦ μ r / r ^ 2` with `ζ`, which is a
multiplicative arithmetic function. So it is the product over the prime factors `p` of `d` of its
value at `p ^ k` (with `k ≥ 1`), and there only the divisors `1` and `p` contribute: `1 - 1 / p ^ 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_141003.main := by
  intro d hd
  let f : ArithmeticFunction ℚ := ⟨fun r => 1 / (r : ℚ) ^ 2, by simp⟩
  have hf1 : ∀ r : ℕ, f r = 1 / (r : ℚ) ^ 2 := fun r => rfl
  have hfm : f.IsMultiplicative := by
    refine ⟨by simp [hf1], fun {m n} _ => ?_⟩
    rw [hf1, hf1, hf1]
    push_cast
    ring
  have hg : (ArithmeticFunction.pmul (ArithmeticFunction.moebius : ArithmeticFunction ℚ) f *
      (ArithmeticFunction.zeta : ArithmeticFunction ℚ)).IsMultiplicative :=
    (ArithmeticFunction.isMultiplicative_moebius.intCast.pmul hfm).mul
      ArithmeticFunction.isMultiplicative_zeta.natCast
  have hgd : ∀ n : ℕ, (ArithmeticFunction.pmul (ArithmeticFunction.moebius : ArithmeticFunction ℚ) f *
      (ArithmeticFunction.zeta : ArithmeticFunction ℚ)) n =
      ∑ r ∈ n.divisors, (ArithmeticFunction.moebius r : ℚ) / (r : ℚ) ^ 2 := by
    intro n
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.intCoe_apply, hf1, mul_one_div]
  have hd0 : d ≠ 0 := hd.ne'
  rw [← hgd, ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hg hd0,
    Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hk : d.factorization p ≠ 0 := by
    rw [← Nat.support_factorization] at hp
    exact Finsupp.mem_support_iff.mp hp
  obtain ⟨m, hm⟩ : ∃ m, d.factorization p = m + 1 := ⟨d.factorization p - 1, by omega⟩
  rw [hm, hgd, Nat.sum_divisors_prime_pow hpp, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero]
  · simp [ArithmeticFunction.moebius_apply_prime hpp]
    ring
  · intro x _
    rw [ArithmeticFunction.moebius_apply_prime_pow hpp (by omega), if_neg (by omega)]
    simp
