import OMAStatements.S_mo_337793
import Mathlib

/-!
Binet’s formula splits the angle into a multiple of two pi and a decaying
term. Divisibility of Fibonacci numbers gives the required even coefficient.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337793.main := by
  have hsmall : |Real.goldenConj ^ 3| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) (abs_lt.mpr
      ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩) (by decide)
  have ht := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hsmall).const_mul
    (Real.pi / Real.sqrt 5)
  rw [mul_zero] at ht
  have hc := (Real.continuous_cos.tendsto 0).comp ht
  rw [Real.cos_zero] at hc
  apply hc.congr
  intro n
  have hd : Nat.fib 3 ∣ Nat.fib (3 * n) := Nat.fib_dvd 3 (3 * n) (dvd_mul_right 3 n)
  change 2 ∣ Nat.fib (3 * n) at hd
  obtain ⟨k, hk⟩ := hd
  have he := Real.coe_fib_eq (3 * n)
  rw [hk, Nat.cast_mul, Nat.cast_ofNat] at he
  change Real.cos (Real.pi / Real.sqrt 5 * (Real.goldenConj ^ 3) ^ n) = _
  rw [← pow_mul, ← Real.cos_add_nat_mul_two_pi _ k]
  congr 1
  linear_combination Real.pi * he
