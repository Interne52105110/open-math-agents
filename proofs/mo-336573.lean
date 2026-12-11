import OMAStatements.S_mo_336573
import Mathlib

/-!
The statement is false for `n = m = 1`, `d = 1`: there `topQuotient 1 1 = k + h`, so the left
side is `h`, and `h = C X` is not in the ideal `(h ^ 2, k ^ 2)`: taking the coefficient of
degree `0` in `k` and then the coefficient of degree `1` in the inner variable gives `1 = 0`.
-/

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336573.main) := by
  intro hmain
  obtain ⟨a, b, hab⟩ := hmain 1 1 one_pos one_pos 1
  have key : OMA.S_mo_336573.topQuotient 1 1 = OMA.S_mo_336573.k + OMA.S_mo_336573.h := by
    rw [OMA.S_mo_336573.topQuotient, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    ring
  have h2 : OMA.S_mo_336573.h
      = OMA.S_mo_336573.h ^ (1 + 1) * a + OMA.S_mo_336573.k ^ (1 + 1) * b := by
    rw [← hab, key, Nat.sub_self, pow_zero]
    ring
  have h3 : ((C X : ℤ[X][X]).coeff 0).coeff 1
      = (((C X : ℤ[X][X]) ^ 2 * a + X ^ 2 * b).coeff 0).coeff 1 :=
    congrArg (fun p : ℤ[X][X] => (p.coeff 0).coeff 1) h2
  have n20 : ¬ (2 ≤ 0) := by norm_num
  have n21 : ¬ (2 ≤ 1) := by norm_num
  have e1 : (((C X : ℤ[X][X]) ^ 2 * a + X ^ 2 * b).coeff 0) = X ^ 2 * a.coeff 0 := by
    rw [← C_pow, coeff_add, coeff_C_mul, coeff_X_pow_mul', if_neg n20, add_zero]
  have e2 : (X ^ 2 * a.coeff 0 : ℤ[X]).coeff 1 = 0 := by
    rw [coeff_X_pow_mul', if_neg n21]
  rw [e1, e2, coeff_C_zero, coeff_X_one] at h3
  exact one_ne_zero h3
