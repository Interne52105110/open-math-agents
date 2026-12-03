import OMAStatements.S_arxiv_1903_07042
import Mathlib

/-!
The algebraic equation is equivalent to the explicit formula for `w`, since `A₂₂` is invertible.
Substituting that formula, the remaining two equations become the reduced ones after expanding
the matrix-vector products; the derivative equation is solved by applying `S⁻¹` (or `S`).
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_07042.main := by
  intro d a m S A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ D hS hA x dx w u y Ared Bred Cred Dred
  have hS1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have hS2 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hA1 : A₂₂⁻¹ * A₂₂ = 1 := Matrix.nonsing_inv_mul A₂₂ hA
  have hA2 : A₂₂ * A₂₂⁻¹ = 1 := Matrix.mul_nonsing_inv A₂₂ hA
  have key : (0 = A₂₁ *ᵥ x + A₂₂ *ᵥ w + B₂ *ᵥ u) ↔
      w = -(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u)) := by
    constructor
    · intro h
      have h1 : A₂₂ *ᵥ w = -(A₂₁ *ᵥ x + B₂ *ᵥ u) := by
        rw [eq_neg_iff_add_eq_zero]
        calc A₂₂ *ᵥ w + (A₂₁ *ᵥ x + B₂ *ᵥ u) = A₂₁ *ᵥ x + A₂₂ *ᵥ w + B₂ *ᵥ u := by abel
          _ = 0 := h.symm
      calc w = A₂₂⁻¹ *ᵥ (A₂₂ *ᵥ w) := by rw [mulVec_mulVec, hA1, one_mulVec]
        _ = -(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u)) := by rw [h1, mulVec_neg]
    · intro h
      rw [h, mulVec_neg, mulVec_mulVec, hA2, one_mulVec]
      abel
  have E1 : ∀ w' : Fin a → ℝ, w' = -(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u)) →
      A₁₁ *ᵥ x + A₁₂ *ᵥ w' + B₁ *ᵥ u =
        (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) *ᵥ x + (B₁ - A₁₂ * A₂₂⁻¹ * B₂) *ᵥ u := by
    intro w' hw
    subst hw
    simp only [mulVec_neg, mulVec_add, mulVec_mulVec, sub_mulVec, Matrix.mul_assoc]
    abel
  have E2 : ∀ w' : Fin a → ℝ, w' = -(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u)) →
      C₁ *ᵥ x + C₂ *ᵥ w' + D *ᵥ u =
        (C₁ - C₂ * A₂₂⁻¹ * A₂₁) *ᵥ x + (D - C₂ * A₂₂⁻¹ * B₂) *ᵥ u := by
    intro w' hw
    subst hw
    simp only [mulVec_neg, mulVec_add, mulVec_mulVec, sub_mulVec, Matrix.mul_assoc]
    abel
  have E3 : S *ᵥ dx = (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) *ᵥ x + (B₁ - A₁₂ * A₂₂⁻¹ * B₂) *ᵥ u ↔
      dx = (S⁻¹ * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)) *ᵥ x + (S⁻¹ * (B₁ - A₁₂ * A₂₂⁻¹ * B₂)) *ᵥ u := by
    constructor
    · intro h
      calc dx = S⁻¹ *ᵥ (S *ᵥ dx) := by rw [mulVec_mulVec, hS1, one_mulVec]
        _ = _ := by rw [h, mulVec_add, mulVec_mulVec, mulVec_mulVec]
    · intro h
      rw [h, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS2,
        Matrix.one_mul, Matrix.one_mul]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hw := key.1 h2
    exact ⟨E3.1 (h1.trans (E1 w hw)), hw, h3.trans (E2 w hw)⟩
  · rintro ⟨h1, hw, h3⟩
    exact ⟨(E3.2 h1).trans (E1 w hw).symm, key.2 hw, h3.trans (E2 w hw).symm⟩
