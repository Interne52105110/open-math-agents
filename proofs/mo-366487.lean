import OMAStatements.S_mo_366487
import Mathlib

/-!
The statement is false. Take p = 10X² + 6X + 1: it is primitive (constant coefficient 1),
irreducible over ℚ (100x² + 60x + 10 = (10x+3)² + 1 > 0, so no rational root), of degree 2,
with the complex roots a = (-3+i)/10, b = (-3-i)/10, so ‖a - b‖ = 1/5. Its Mahler measure M
is positive and at most the sum of the absolute values of the coefficients, 17 < 25, so the
right-hand side 1/√M exceeds 1/5.
-/

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366487.main) := by
  intro h
  have hq : ((C 10 * X ^ 2 + C 6 * X + C 1 : ℤ[X]).map (Int.castRingHom ℂ))
      = C (10 : ℂ) * X ^ 2 + C 6 * X + C 1 := by
    simp
    rfl
  have hqQ : ((C 10 * X ^ 2 + C 6 * X + C 1 : ℤ[X]).map (Int.castRingHom ℚ))
      = C (10 : ℚ) * X ^ 2 + C 6 * X + C 1 := by
    simp
    rfl
  have hdZ : (C 10 * X ^ 2 + C 6 * X + C 1 : ℤ[X]).natDegree = 2 :=
    natDegree_quadratic (by norm_num)
  have hdC : (C (10 : ℂ) * X ^ 2 + C 6 * X + C 1).natDegree = 2 :=
    natDegree_quadratic (by norm_num)
  have hprim : (C 10 * X ^ 2 + C 6 * X + C 1 : ℤ[X]).IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    have h0 := hr 0
    rw [show (C 10 * X ^ 2 + C 6 * X + C 1 : ℤ[X]).coeff 0 = 1 by simp] at h0
    exact isUnit_of_dvd_one h0
  have hirr : Irreducible ((C 10 * X ^ 2 + C 6 * X + C 1 : ℤ[X]).map (Int.castRingHom ℚ)) := by
    rw [hqQ]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_quadratic (by norm_num)]
      decide
    · intro x hx
      simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
      nlinarith [sq_nonneg (10 * x + 3)]
  have hra : ((C 10 * X ^ 2 + C 6 * X + C 1 : ℤ[X]).map (Int.castRingHom ℂ)).IsRoot
      ((-3 + Complex.I) / 10) := by
    rw [hq]
    simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination (1 / 10 : ℂ) * Complex.I_sq
  have hrb : ((C 10 * X ^ 2 + C 6 * X + C 1 : ℤ[X]).map (Int.castRingHom ℂ)).IsRoot
      ((-3 - Complex.I) / 10) := by
    rw [hq]
    simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination (1 / 10 : ℂ) * Complex.I_sq
  have hne : (-3 + Complex.I) / 10 ≠ (-3 - Complex.I) / 10 := by
    intro hab
    have := congrArg Complex.im hab
    norm_num at this
  have hn : ‖(-3 + Complex.I) / 10 - (-3 - Complex.I) / 10‖ = 1 / 5 := by
    rw [show (-3 + Complex.I) / 10 - (-3 - Complex.I) / 10 = Complex.I / 5 by ring]
    simp
  have hne0 : (C (10 : ℂ) * X ^ 2 + C 6 * X + C 1) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdC
    exact absurd hdC (by norm_num)
  have hsum : (C (10 : ℂ) * X ^ 2 + C 6 * X + C 1).sum (fun _ a => ‖a‖) = 17 := by
    rw [Polynomial.sum_over_range' _ (fun _ => norm_zero) 3 (by rw [hdC]; norm_num)]
    norm_num [Finset.sum_range_succ, coeff_one, coeff_X]
  have hM : (C (10 : ℂ) * X ^ 2 + C 6 * X + C 1).mahlerMeasure ≤ 17 :=
    (mahlerMeasure_le_sum_norm_coeff _).trans (le_of_eq hsum)
  have hMpos : 0 < (C (10 : ℂ) * X ^ 2 + C 6 * X + C 1).mahlerMeasure :=
    mahlerMeasure_pos_of_ne_zero hne0
  have h' := h _ _ _ hprim hirr (by rw [hdZ]) hra hrb hne
  rw [hdZ, hn, hq, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
    ← Real.sqrt_eq_rpow] at h'
  have hs : 0 < √((C (10 : ℂ) * X ^ 2 + C 6 * X + C 1).mahlerMeasure) := Real.sqrt_pos.2 hMpos
  have h5 : √((C (10 : ℂ) * X ^ 2 + C 6 * X + C 1).mahlerMeasure) < 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have := one_div_lt_one_div_of_lt hs h5
  linarith
