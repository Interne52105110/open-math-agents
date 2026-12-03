import OMAStatements.S_mo_483445
import Mathlib

/-!
Counterexample: k = 2, p = (3, 2), a = (2, 1), L = (1, 0), x = 1. The left exponent is
2 pi i * 6 * (1/9) = 2 pi i * (2/3), the right one is 2 pi i * (1/3). Equal exponentials
would force 2/3 = 1/3 + n for an integer n, i.e. 3 n = 1, impossible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_483445.main := by
  intro h
  have h1 := h 2 ![3, 2] ![2, 1] ![1, 0] 1
    (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩) (by decide)
  have e1 : (∏ j : Fin 2, OMA.S_mo_483445.localC ((![3, 2] : Fin 2 → ℕ) j)
      ((![2, 1] : Fin 2 → ℕ) j)) = 6 := by
    norm_num [Fin.prod_univ_two, OMA.S_mo_483445.localC]
  have e2 : (∑ j : Fin 2, (((![1, 0] : Fin 2 → ℤ) j : ℂ)) /
      OMA.S_mo_483445.primePower ((![3, 2] : Fin 2 → ℕ) j) ((![2, 1] : Fin 2 → ℕ) j)) = 1 / 9 := by
    norm_num [Fin.sum_univ_two, OMA.S_mo_483445.primePower]
  have e3 : (∑ j : Fin 2, (((![1, 0] : Fin 2 → ℤ) j : ℂ)) /
      OMA.S_mo_483445.localD ((![3, 2] : Fin 2 → ℕ) j) ((![2, 1] : Fin 2 → ℕ) j)) = 1 / 3 := by
    norm_num [Fin.sum_univ_two, OMA.S_mo_483445.localD]
  rw [e1, e2, e3, Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨n, hn⟩ := h1
  push_cast at hn
  have hA : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) * (3 * (n : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * 1 := by
    linear_combination (-3 : ℂ) * hn
  have h3 : (3 : ℂ) * (n : ℂ) = 1 := mul_left_cancel₀ hA h2
  have h4 : (3 : ℤ) * n = 1 := by exact_mod_cast h3
  omega
