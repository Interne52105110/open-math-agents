import OMAStatements.S_mo_98197
import Mathlib

/-!
A singular symmetric `S` kills some `v ≠ 0`. With `N = |v|²` and `P = N • 1 - v vᵀ` one has
`∑ S i j * P i j = N * tr S` (because `S v = 0`) and `∑ (P i j)² = 2 N²`, so Cauchy-Schwarz gives
`N² (tr S)² ≤ 2 N² ∑ (S i j)²`, which is `N² * q₀(S) ≥ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_98197.main := by
  intro S hS hdet
  obtain ⟨v, hv, hSv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have e0 := congrFun hSv 0
  have e1 := congrFun hSv 1
  have e2 := congrFun hSv 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply] at e0 e1 e2
  have s10 : S 1 0 = S 0 1 := hS.apply 0 1
  have s20 : S 2 0 = S 0 2 := hS.apply 0 2
  have s21 : S 2 1 = S 1 2 := hS.apply 1 2
  have hN : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    by_contra hcon
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    exact hv (funext fun i => by fin_cases i <;> simp [h0, h1, h2])
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => S p.1 p.2)
    (fun p => (if p.1 = p.2 then v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 else 0) - v p.1 * v p.2)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three] at cs
  have n01 : ((0 : Fin 3) = 1) = False := eq_false (by decide)
  have n02 : ((0 : Fin 3) = 2) = False := eq_false (by decide)
  have n10 : ((1 : Fin 3) = 0) = False := eq_false (by decide)
  have n12 : ((1 : Fin 3) = 2) = False := eq_false (by decide)
  have n20 : ((2 : Fin 3) = 0) = False := eq_false (by decide)
  have n21 : ((2 : Fin 3) = 1) = False := eq_false (by decide)
  simp only [n01, n02, n10, n12, n20, n21, if_false, if_true, s10, s20, s21] at cs e1 e2
  have h0 : (S 0 0 * v 0 + S 0 1 * v 1 + S 0 2 * v 2) * (v 0 * (2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
      (S 0 0 + S 1 1 + S 2 2) - (v 0 * (S 0 0 * v 0 + S 0 1 * v 1 + S 0 2 * v 2) +
        v 1 * (S 0 1 * v 0 + S 1 1 * v 1 + S 1 2 * v 2) +
        v 2 * (S 0 2 * v 0 + S 1 2 * v 1 + S 2 2 * v 2)))) = 0 := by rw [e0, zero_mul]
  have h1 : (S 0 1 * v 0 + S 1 1 * v 1 + S 1 2 * v 2) * (v 1 * (2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
      (S 0 0 + S 1 1 + S 2 2) - (v 0 * (S 0 0 * v 0 + S 0 1 * v 1 + S 0 2 * v 2) +
        v 1 * (S 0 1 * v 0 + S 1 1 * v 1 + S 1 2 * v 2) +
        v 2 * (S 0 2 * v 0 + S 1 2 * v 1 + S 2 2 * v 2)))) = 0 := by rw [e1, zero_mul]
  have h2 : (S 0 2 * v 0 + S 1 2 * v 1 + S 2 2 * v 2) * (v 2 * (2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
      (S 0 0 + S 1 1 + S 2 2) - (v 0 * (S 0 0 * v 0 + S 0 1 * v 1 + S 0 2 * v 2) +
        v 1 * (S 0 1 * v 0 + S 1 1 * v 1 + S 1 2 * v 2) +
        v 2 * (S 0 2 * v 0 + S 1 2 * v 1 + S 2 2 * v 2)))) = 0 := by rw [e2, zero_mul]
  have key : 0 ≤ (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ^ 2 *
      ((S 0 0 + S 1 1 + S 2 2) ^ 2 -
        4 * (S 0 0 * S 1 1 - S 0 1 ^ 2 + S 2 2 * S 1 1 - S 1 2 ^ 2 + S 0 0 * S 2 2 - S 0 2 ^ 2)) := by
    linarith [cs, h0, h1, h2]
  unfold OMA.S_mo_98197.q0
  exact le_of_not_gt fun hlt => absurd key (not_le.2 (mul_neg_of_pos_of_neg (pow_pos hN 2) hlt))
