import OMAStatements.S_mo_98860
import Mathlib

/-!
Let `y = A⁻¹ b`, so `A y = b` and `c = b ⬝ y = y ⬝ A y > 0` since `y ≠ 0`. Direct computation
gives `b ⬝ x* = 1` and `x* ⬝ A x* = c⁻¹`. For `b ⬝ x = 1`, put `d = x - x*`; then
`d ⬝ A x* = c⁻¹ (b ⬝ d) = 0`, so by symmetry `x ⬝ A x = x* ⬝ A x* + d ⬝ A d`, and
`d ⬝ A d > 0` unless `d = 0`.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_98860.main := by
  intro n A b hA hb c xStar
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det (A := A)).mp hA.isUnit
  have hy : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (A := A) hdet, Matrix.one_mulVec]
  have hH : Aᴴ = A := hA.1
  have hT : Aᵀ = A := (Matrix.conjTranspose_eq_transpose_of_trivial A).symm.trans hH
  have hsym : ∀ u v : Fin n → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    intro u v
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hT]
  have hpos : ∀ d : Fin n → ℝ, d ≠ 0 → 0 < d ⬝ᵥ (A *ᵥ d) := by
    intro d hd
    have h := hA.dotProduct_mulVec_pos hd
    rwa [star_trivial] at h
  have hnn : ∀ d : Fin n → ℝ, 0 ≤ d ⬝ᵥ (A *ᵥ d) := by
    intro d
    by_cases hd : d = 0
    · simp [hd]
    · exact (hpos d hd).le
  have hy0 : A⁻¹ *ᵥ b ≠ 0 := by
    intro h
    apply hb
    rw [← hy, h, Matrix.mulVec_zero]
  have hc' : c = (A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ b)) := by
    rw [hy]
    exact dotProduct_comm _ _
  have hcpos : 0 < c := by
    rw [hc']
    exact hpos _ hy0
  have hyb : (A⁻¹ *ᵥ b) ⬝ᵥ b = c := dotProduct_comm _ _
  have hbS : b ⬝ᵥ xStar = 1 := by
    show b ⬝ᵥ (c⁻¹ • (A⁻¹ *ᵥ b)) = 1
    rw [dotProduct_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hcpos.ne'
  have hAx : A *ᵥ xStar = c⁻¹ • b := by
    show A *ᵥ (c⁻¹ • (A⁻¹ *ᵥ b)) = c⁻¹ • b
    rw [Matrix.mulVec_smul, hy]
  have hval : xStar ⬝ᵥ (A *ᵥ xStar) = c⁻¹ := by
    rw [hAx]
    show (c⁻¹ • (A⁻¹ *ᵥ b)) ⬝ᵥ (c⁻¹ • b) = c⁻¹
    rw [smul_dotProduct, dotProduct_smul, hyb, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel₀ hcpos.ne', mul_one]
  refine ⟨hcpos, hbS, hval, ?_⟩
  intro x hbx
  have hcross : (x - xStar) ⬝ᵥ (A *ᵥ xStar) = 0 := by
    rw [hAx, dotProduct_smul, dotProduct_comm, dotProduct_sub, hbx, hbS, sub_self, smul_zero]
  have hexp : x ⬝ᵥ (A *ᵥ x) =
      xStar ⬝ᵥ (A *ᵥ xStar) + (x - xStar) ⬝ᵥ (A *ᵥ (x - xStar)) := by
    have h1 : x ⬝ᵥ (A *ᵥ x) =
        (xStar + (x - xStar)) ⬝ᵥ (A *ᵥ (xStar + (x - xStar))) := by
      rw [add_sub_cancel]
    rw [h1, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hsym xStar (x - xStar), hcross]
    ring
  refine ⟨?_, ?_⟩
  · rw [hexp]
    exact le_add_of_nonneg_right (hnn _)
  · rw [hexp]
    constructor
    · intro h
      have h0 : (x - xStar) ⬝ᵥ (A *ᵥ (x - xStar)) = 0 := by linarith
      by_contra hne
      exact (hpos _ (sub_ne_zero.mpr hne)).ne' h0
    · intro h
      rw [h, sub_self, Matrix.mulVec_zero, dotProduct_zero, add_zero]
