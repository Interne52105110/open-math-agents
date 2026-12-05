import OMAStatements.S_mo_482888
import Mathlib

/-!
The discriminant of the monic quintic `F` equals `Res(F, F', 5, 4)` (Mathlib's `resultant_deriv`).
We compute that resultant by hand: `F' = 5 X (X^3 + 2a)`, the resultant is multiplicative,
`Res(X, F) = F(0) = -a`, and `Res(X^3 + 2a, F)` reduces by Euclidean steps
(`F = a (3X^2 - 1) + (X^3 + 2a) X^2`, then `3 (X^3 + 2a) = (X + 6a) + (3X^2 - 1) X`)
to an evaluation at `X = -6a`.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_482888.main := by
  intro a
  set F : ℂ[X] := X ^ 5 + C (5 * a) * X ^ 2 - C a with hF
  have hdeg : F.natDegree = 5 := by rw [hF]; compute_degree!
  have hF5 : F.natDegree ≤ 5 := hdeg.le
  have hlc : F.leadingCoeff = 1 := by
    rw [leadingCoeff, hdeg, hF, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow_self, coeff_C]
    simp
  have hpos : 0 < F.degree := by
    rw [← natDegree_pos_iff_degree_pos, hdeg]; norm_num
  have key := resultant_deriv hpos
  rw [hdeg, hlc] at key
  norm_num at key
  have hd : derivative F = C 5 * (X * (X ^ 3 + C (2 * a))) := by
    rw [hF]; simp [map_ofNat]; ring
  have h1 : resultant F (derivative F) 5 4 = resultant (derivative F) F 4 5 := by
    rw [resultant_comm]; norm_num
  have h2 : resultant (derivative F) F 4 5 =
      5 ^ 5 * (resultant X F 1 5 * resultant (X ^ 3 + C (2 * a)) F 3 5) := by
    rw [hd, resultant_C_mul_left]
    congr 1
    have e := resultant_mul_left (X : ℂ[X]) (X ^ 3 + C (2 * a)) F 5 hF5
    rw [natDegree_X, natDegree_X_pow_add_C] at e
    exact e
  have h3 : resultant X F 1 5 = -a := by
    have e := resultant_X_sub_C_left F 5 0 hF5
    rw [map_zero, sub_zero] at e
    rw [e, hF]; simp
  have h4 : resultant (X ^ 3 + C (2 * a)) F 3 5 =
      resultant (C a * (C 3 * X ^ 2 - 1)) (X ^ 3 + C (2 * a)) 2 3 := by
    have hs : F = (C a * (C 3 * X ^ 2 - 1)) + (X ^ 3 + C (2 * a)) * X ^ 2 := by
      rw [hF]; simp only [map_mul, map_ofNat]; ring
    rw [hs, resultant_add_mul_right (X ^ 3 + C (2 * a)) (C a * (C 3 * X ^ 2 - 1)) (X ^ 2) 3 5
      (by simp) natDegree_X_pow_add_C.le]
    have hh2 : (C a * (C 3 * X ^ 2 - 1) : ℂ[X]).natDegree ≤ 2 := by compute_degree
    have e := resultant_add_right_deg (X ^ 3 + C (2 * a)) (C a * (C 3 * X ^ 2 - 1)) 3 2 3 hh2
    have hc : (X ^ 3 + C (2 * a) : ℂ[X]).coeff 3 = 1 := by simp
    rw [hc, one_pow, one_mul] at e
    refine e.trans ?_
    rw [resultant_comm]; norm_num
  have h5 : resultant (C a * (C 3 * X ^ 2 - 1)) (X ^ 3 + C (2 * a)) 2 3 =
      a ^ 3 * (108 * a ^ 2 - 1) := by
    rw [resultant_C_mul_left]
    congr 1
    have h9 : resultant (C 3 * X ^ 2 - 1) (C 3 * (X ^ 3 + C (2 * a))) 2 3 =
        9 * resultant (C 3 * X ^ 2 - 1) (X ^ 3 + C (2 * a)) 2 3 := by
      rw [resultant_C_mul_right]; norm_num
    have hs2 : (C 3 * (X ^ 3 + C (2 * a)) : ℂ[X]) = (X + C (6 * a)) + (C 3 * X ^ 2 - 1) * X := by
      simp only [map_mul, map_ofNat]; ring
    have hq2 : (C 3 * X ^ 2 - 1 : ℂ[X]).natDegree ≤ 2 := by compute_degree
    have hl : (X + C (6 * a) : ℂ[X]).natDegree ≤ 1 := by compute_degree
    have e1 := resultant_add_mul_right (C 3 * X ^ 2 - 1) (X + C (6 * a)) X 2 3 (by simp) hq2
    rw [← hs2, h9] at e1
    have e2 := resultant_add_right_deg (C 3 * X ^ 2 - 1) (X + C (6 * a)) 2 1 2 hl
    have hc2 : (C 3 * X ^ 2 - 1 : ℂ[X]).coeff 2 = 3 := by simp [coeff_one]
    have e3 := resultant_X_add_C_right (C 3 * X ^ 2 - 1) 2 (6 * a) hq2
    rw [e3, hc2] at e2
    have h9' : (9 : ℂ) * resultant (C 3 * X ^ 2 - 1) (X ^ 3 + C (2 * a)) 2 3 =
        9 * (108 * a ^ 2 - 1) := by
      rw [e1]
      refine e2.trans ?_
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
      ring
    exact mul_left_cancel₀ (by norm_num) h9'
  rw [← key, h1, h2, h3, h4, h5]
  ring
