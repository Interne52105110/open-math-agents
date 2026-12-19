import OMAStatements.S_mo_472150
import Mathlib

/-!
The Jordan totient (extended by zero at `0`) is a multiplicative arithmetic function, so its
divisor sum (its product with `ζ`) is multiplicative too. Both sides of the identity are therefore
determined by their values at prime powers, where the divisor sum telescopes:
`p ^ (a k) + p ^ ((a + 1) k) (1 - 1 / p ^ k) = p ^ ((a + 1) k)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_472150.main := by
  intro k n hn
  let J : ArithmeticFunction ℚ :=
    ⟨fun m => if m = 0 then 0 else OMA.S_mo_472150.jordan k m, if_pos rfl⟩
  have hJapp : ∀ m, J m = if m = 0 then 0 else OMA.S_mo_472150.jordan k m := fun m => rfl
  have hJ : J.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨?_, fun {a b} ha hb hab => ?_⟩
    · rw [hJapp, if_neg one_ne_zero]
      simp [OMA.S_mo_472150.jordan]
    · rw [hJapp, hJapp, hJapp, if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb]
      unfold OMA.S_mo_472150.jordan
      rw [Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors, Nat.cast_mul,
        mul_pow]
      ring
  have hS : ∀ m, ∑ d ∈ m.divisors, OMA.S_mo_472150.jordan k d
      = (J * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℚ)) m := by
    intro m
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hJapp, if_neg (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
  have hM := hJ.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hpp : ∀ p a : ℕ, p.Prime →
      ∑ d ∈ (p ^ a).divisors, OMA.S_mo_472150.jordan k d = ((p ^ a : ℕ) : ℚ) ^ k := by
    intro p a hp
    rw [Nat.sum_divisors_prime_pow hp]
    induction a with
    | zero => simp [OMA.S_mo_472150.jordan]
    | succ a ih =>
      rw [Finset.sum_range_succ, ih]
      have hx : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      rw [OMA.S_mo_472150.jordan, Nat.primeFactors_prime_pow (Nat.succ_ne_zero a) hp,
        Finset.prod_singleton]
      push_cast
      linear_combination (-((p : ℚ) ^ a) ^ k) * (mul_inv_cancel₀ hx)
  have h2 := Nat.multiplicative_factorization (fun m : ℕ => (m : ℚ) ^ k)
    (fun a b _ => by simp only [Nat.cast_mul, mul_pow]) (by simp) hn.ne'
  rw [hS, ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hM hn.ne']
  refine Eq.trans ?_ h2.symm
  apply Finsupp.prod_congr
  intro p hp
  rw [Nat.support_factorization] at hp
  rw [← hS, hpp p _ (Nat.prime_of_mem_primeFactors hp)]
