import OMAStatements.S_mo_310493
import Mathlib

/-!
Take `μ j = ± halfWeight (t j)` as forced. The sum over occupancy patterns factors as
`∏ j, (-h j + (h j)⁻¹)`, and `det (1 - blockDiagonal R) = ∏ j, (2 - 2 cos (t j))` with
`2 cos (t j) = h j ^ 2 + (h j)⁻¹ ^ 2`. Each quotient factor is `h j / (h j ^ 2 - 1)`, and the
sign from `s` is carried by the first plane.
-/

open OMA.S_mo_310493 in
theorem OMA.solution : type_of% @OMA.S_mo_310493.main := by
  intro k t s ht
  have he : ∀ j, halfWeight (t j) ≠ 0 := fun j => Complex.exp_ne_zero _
  have H1 : ∀ j, halfWeight (t j) ^ 2 = eigenvalue (t j) := by
    intro j
    rw [halfWeight, eigenvalue, sq, ← Complex.exp_add]
    congr 1
    ring
  have hE : ∀ j, halfWeight (t j) ^ 2 - 1 ≠ 0 := fun j => by
    rw [H1]
    exact sub_ne_zero.mpr (ht j)
  have hcos : ∀ j, 2 * Complex.cos (t j) =
      halfWeight (t j) ^ 2 + (halfWeight (t j))⁻¹ ^ 2 := by
    intro j
    rw [Complex.two_cos, halfWeight,
      show (t j : ℂ) * Complex.I = t j / 2 * Complex.I + t j / 2 * Complex.I by ring,
      show -(t j : ℂ) * Complex.I = -(t j / 2 * Complex.I) + -(t j / 2 * Complex.I) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_neg]
    ring
  have F : ∀ j, (-halfWeight (t j) + (halfWeight (t j))⁻¹) /
      (2 - (halfWeight (t j) ^ 2 + (halfWeight (t j))⁻¹ ^ 2)) =
      halfWeight (t j) / (eigenvalue (t j) - 1) := by
    intro j
    have h0 := mul_inv_cancel₀ (he j)
    have hd : 2 - (halfWeight (t j) ^ 2 + (halfWeight (t j))⁻¹ ^ 2) =
        -(halfWeight (t j) ^ 2 - 1) ^ 2 * (halfWeight (t j))⁻¹ ^ 2 := by
      linear_combination (halfWeight (t j) * (halfWeight (t j))⁻¹ + 1) *
        (halfWeight (t j) ^ 2 - 2) * h0
    have hb : 2 - (halfWeight (t j) ^ 2 + (halfWeight (t j))⁻¹ ^ 2) ≠ 0 := by
      rw [hd]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (hE j)))
        (pow_ne_zero 2 (inv_ne_zero (he j)))
    rw [← H1, div_eq_div_iff hb (hE j)]
    linear_combination (halfWeight (t j) + (halfWeight (t j))⁻¹) * h0
  have Dr : (1 - Matrix.blockDiagonal (fun j => rotationPlane (t j))).det =
      ∏ j, (2 - 2 * Real.cos (t j)) := by
    rw [← Matrix.blockDiagonal_one, ← Matrix.blockDiagonal_sub, Matrix.det_blockDiagonal]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Matrix.det_fin_two]
    simp [rotationPlane]
    nlinarith [Real.sin_sq_add_cos_sq (t j)]
  have S : ∑ b : Fin (k + 1) → Bool, ∏ j, (if b j then -halfWeight (t j)
      else (halfWeight (t j))⁻¹) = ∏ j, (-halfWeight (t j) + (halfWeight (t j))⁻¹) := by
    rw [Finset.prod_congr rfl fun j _ => (show -halfWeight (t j) + (halfWeight (t j))⁻¹ =
      ∑ b : Bool, if b then -halfWeight (t j) else (halfWeight (t j))⁻¹ by simp),
      Fintype.prod_sum]
  refine ⟨fun j => if s && (j == 0) then -halfWeight (t j) else halfWeight (t j),
    fun j => rfl, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · rw [neg_sq, H1]
    · exact H1 j
  · rw [spinSupertrace, S, Dr, Complex.ofReal_prod]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
      hcos]
    rw [mul_div_assoc, ← Finset.prod_div_distrib, Finset.prod_congr rfl fun j _ => F j]
    cases s
    · simp
    · simp [Fin.prod_univ_succ]
      ring
