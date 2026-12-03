import OMAStatements.S_arxiv_2506_03692
import Mathlib

/-!
Write w = Tᵀ x. Then the quadratic forms in x become w ⬝ w and w ⬝ (D w), the linear terms become
d ⬝ w and e ⬝ w, and both identities follow by expanding y x = w + d bilinearly. The constant c is
a sum of squares by the first identity at a feasible point, and y is an affine bijection with
inverse z ↦ (T⁻¹)ᵀ (z - d).
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692.main := by
  intro ι _ _ T a b₀ b₁ c₀ c₁ A₀ A₁ hA₀ hA₁ hx d e y c b k
  subst hA₀ hA₁
  have F1 : ∀ u v : ι → ℝ, u ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ v) = ((T : Matrix ι ι ℝ) *ᵥ u) ⬝ᵥ v := by
    intro u v
    rw [dotProduct_mulVec, vecMul_transpose]
  have F2d : (T : Matrix ι ι ℝ) *ᵥ d = b₁ := by
    show (T : Matrix ι ι ℝ) *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₁) = b₁
    rw [mulVec_mulVec, T.mul_inv, one_mulVec]
  have F2e : (T : Matrix ι ι ℝ) *ᵥ e = b₀ := by
    show (T : Matrix ι ι ℝ) *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₀) = b₀
    rw [mulVec_mulVec, T.mul_inv, one_mulVec]
  have hd : ∀ x, d ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) = b₁ ⬝ᵥ x := by
    intro x
    rw [F1, F2d]
  have he : ∀ x, e ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) = b₀ ⬝ᵥ x := by
    intro x
    rw [F1, F2e]
  have F3a : ∀ x, x ⬝ᵥ (((T : Matrix ι ι ℝ) * (T : Matrix ι ι ℝ)ᵀ) *ᵥ x)
      = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) := by
    intro x
    rw [← mulVec_mulVec, dotProduct_comm, ← F1]
  have F3b : ∀ x, x ⬝ᵥ (((T : Matrix ι ι ℝ) * diagonal a * (T : Matrix ι ι ℝ)ᵀ) *ᵥ x)
      = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ (diagonal a *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x)) := by
    intro x
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, ← F1]
    exact dotProduct_comm _ _
  have F4 : ∀ u v : ι → ℝ, u ⬝ᵥ (diagonal a *ᵥ v) = v ⬝ᵥ (diagonal a *ᵥ u) := by
    intro u v
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : ∀ x, x ⬝ᵥ (((T : Matrix ι ι ℝ) * (T : Matrix ι ι ℝ)ᵀ) *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁
      = y x ⬝ᵥ y x - c := by
    intro x
    show _ = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) - (d ⬝ᵥ d - c₁)
    rw [F3a x, ← hd x]
    generalize (T : Matrix ι ι ℝ)ᵀ *ᵥ x = w
    have hc : w ⬝ᵥ d = d ⬝ᵥ w := dotProduct_comm _ _
    simp only [add_dotProduct, dotProduct_add]
    linarith
  have h2 : ∀ x, x ⬝ᵥ (((T : Matrix ι ι ℝ) * diagonal a * (T : Matrix ι ι ℝ)ᵀ) *ᵥ x)
      + 2 * (b₀ ⬝ᵥ x) + c₀ = y x ⬝ᵥ (diagonal a *ᵥ y x) - 2 * (b ⬝ᵥ y x) + k := by
    intro x
    show _ = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ (diagonal a *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d))
      - 2 * ((diagonal a *ᵥ d - e) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d))
      + (d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀)
    rw [F3b x, ← he x]
    generalize (T : Matrix ι ι ℝ)ᵀ *ᵥ x = w
    have q1 : w ⬝ᵥ (diagonal a *ᵥ d) = d ⬝ᵥ (diagonal a *ᵥ w) := F4 _ _
    have q2 : (diagonal a *ᵥ d) ⬝ᵥ w = w ⬝ᵥ (diagonal a *ᵥ d) := dotProduct_comm _ _
    have q3 : (diagonal a *ᵥ d) ⬝ᵥ d = d ⬝ᵥ (diagonal a *ᵥ d) := dotProduct_comm _ _
    simp only [mulVec_add, add_dotProduct, dotProduct_add, sub_dotProduct]
    linarith
  refine ⟨?_, ?_, fun x => ⟨h1 x, h2 x⟩⟩
  · rw [Function.bijective_iff_has_inverse]
    refine ⟨fun z => (↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (z - d), ?_, ?_⟩
    · intro x
      show (↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d - d) = x
      rw [add_sub_cancel_right, mulVec_mulVec, ← transpose_mul, T.mul_inv, transpose_one,
        one_mulVec]
    · intro z
      show (T : Matrix ι ι ℝ)ᵀ *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (z - d)) + d = z
      rw [mulVec_mulVec, ← transpose_mul, T.inv_mul, transpose_one, one_mulVec, sub_add_cancel]
  · obtain ⟨x₀, hx₀⟩ := hx
    have h := h1 x₀
    have hs : 0 ≤ y x₀ ⬝ᵥ y x₀ := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
