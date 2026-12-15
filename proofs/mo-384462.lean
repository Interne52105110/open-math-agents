import OMAStatements.S_mo_384462
import Mathlib

/-!
Expand the squared norm as a double sum. Each nonconstant frequency
integrates to zero over a period. Compare the remaining weights termwise.
-/

open OMA.S_mo_384462 in
open scoped ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_384462.main := by
  intro q hq N a σ T
  have hq0 : 0 < q := by linarith
  have hl := Real.log_pos hq
  have ht : 0 < T := by unfold T; positivity
  refine ⟨?_, ?_, ?_⟩
  · let b (n : Fin N) := a n * Complex.exp (↑(-(n.val : ℝ) * σ * Real.log q))
    let c (n m : Fin N) : ℂ := ((m.val : ℂ) - n.val) * Real.log q * Complex.I
    let f (n m : Fin N) (t : ℝ) :=
      b n * conj (b m) * Complex.exp (c n m * t)
    have expand (t : ℝ) : (↑(‖dirichletPoly q N a σ t‖ ^ 2) : ℂ) =
        ∑ n, ∑ m, f n m t := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      unfold dirichletPoly
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      simp only [f, b, c, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
        Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast,
        map_add, map_neg, map_natCast]
      rw [mul_mul_mul_comm, ← Complex.exp_add, mul_mul_mul_comm (a n)
        (Complex.exp _) (conj (a m)), ← Complex.exp_add, mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
      congr 2
      ring
    have orth (n m : Fin N) :
        (∫ t in (0 : ℝ)..T, f n m t) =
          if m = n then (T : ℂ) * ↑(‖a n‖ ^ 2 * q ^ (-(2 * (n.val : ℝ)) * σ)) else 0 := by
      by_cases h : m = n
      · subst m
        simp only [if_pos, f, c, sub_self, zero_mul, Complex.exp_zero, mul_one,
          intervalIntegral.integral_const, sub_zero, Complex.real_smul]
        unfold b
        rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, mul_mul_mul_comm,
          Complex.mul_conj', ← Complex.exp_add, Real.rpow_def_of_pos hq0,
          Complex.ofReal_mul (‖a n‖ ^ 2), Complex.ofReal_pow, Complex.ofReal_exp]
        push_cast
        congr 3
        ring
      rw [if_neg h]
      have hmn : (m.val : ℂ) ≠ n.val := by exact_mod_cast (mt Fin.ext h)
      have hc : c n m ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hmn)
        (Complex.ofReal_ne_zero.mpr hl.ne')) Complex.I_ne_zero
      have per : Complex.exp (c n m * T) = 1 := by
        convert Complex.exp_int_mul_two_pi_mul_I ((m.val : ℤ) - n.val) using 2
        unfold c T
        push_cast
        have hn := Complex.ofReal_ne_zero.mpr hl.ne'
        field_simp
      unfold f
      rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc, per]
      simp
    have ct (n m : Fin N) : Continuous (f n m) := by unfold f; fun_prop
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_inv, ← intervalIntegral.integral_ofReal]
    simp_rw [expand]
    rw [intervalIntegral.integral_finsetSum (f := fun n t => ∑ m, f n m t)
      (fun n _ => (continuous_finsetSum _ fun m _ => ct n m).intervalIntegrable _ _)]
    have row (n : Fin N) : (∫ t in (0 : ℝ)..T, ∑ m, f n m t) =
        (T : ℂ) * ↑(‖a n‖ ^ 2 * q ^ (-(2 * (n.val : ℝ)) * σ)) := by
      rw [intervalIntegral.integral_finsetSum (f := f n)
        (fun m _ => (ct n m).intervalIntegrable _ _)]
      simp [orth]
    simp_rw [row]
    rw [← Finset.mul_sum, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr ht.ne'),
      Complex.ofReal_sum]
  · intro hs
    apply Finset.sum_le_sum
    intro n _
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n.val) (sub_nonneg.mpr hs)]
  · intro hs _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    rw [mul_left_comm, ← Real.rpow_add hq0]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have hn : (n.val : ℝ) ≤ ↑(N - 1 : ℕ) := by exact_mod_cast Nat.le_sub_one_of_lt n.isLt
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 1 - 2 * σ by linarith)]
