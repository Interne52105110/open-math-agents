import OMAStatements.S_mo_254941
import Mathlib

/-!
By the Leibniz rule, with the `i`-th derivative of `exp (-t)` equal to `(-1)^i exp (-t)` and the
`k`-th derivative of `t^m` equal to `m.descFactorial k * t^(m-k)`, we get
`exp 1 * iteratedDeriv n (exp (-t) * t^(n+a)) 1 = laguerreNumerator n a`, hence
`laguerre n a 1 = laguerreNumerator n a / n!`. Both parts follow by algebra.
-/

theorem OMA.solution : type_of% @OMA.S_mo_254941.main := by
  intro n a _
  have hD : ∀ m : ℕ, Real.exp 1 *
      iteratedDeriv m (fun t : ℝ => Real.exp ((-1) * t) * t ^ (m + a)) 1 =
        (OMA.S_mo_254941.laguerreNumerator m a : ℝ) := by
    intro m
    have hf : ContDiff ℝ m (fun t : ℝ => Real.exp ((-1) * t)) := by fun_prop
    have hg : ContDiff ℝ m (fun t : ℝ => t ^ (m + a)) := by fun_prop
    rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt]
    simp only [iteratedDeriv_exp_const_mul, iteratedDeriv_pow, one_pow, mul_one]
    rw [OMA.S_mo_254941.laguerreNumerator, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]
      norm_num
    linear_combination ((m.choose i : ℝ) * (-1) ^ i * ((m + a).descFactorial (m - i) : ℝ)) * he
  have hL : ∀ m : ℕ, OMA.S_mo_254941.laguerre m a 1 =
      (OMA.S_mo_254941.laguerreNumerator m a : ℝ) / (m.factorial : ℝ) := by
    intro m
    rw [OMA.S_mo_254941.laguerre, one_pow, mul_one, hD]
  refine ⟨?_, fun hN => ?_⟩
  · rw [hL, div_eq_zero_iff, Int.cast_eq_zero]
    have : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h this
    · exact Or.inl
  · have hN' : (OMA.S_mo_254941.laguerreNumerator n a : ℝ) ≠ 0 := Int.cast_ne_zero.2 hN
    have hf : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [hL, hL, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_div_div_eq,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hn1 hf) hN') (mul_ne_zero hn1 hN')]
    ring
