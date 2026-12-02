import OMAStatements.S_arxiv_2603_21457
import Mathlib

/-!
H is symmetric with nonzero determinant, so H₂ = fromBlocks H 0 0 H is symmetric and invertible.
With B = fromBlocks (-E) L L (-E) we get H₂ C = B / 2 and Cᵀ H₂ = Bᵀ / 2, where Eᵀ = E and
Lᵀ = -L. The block form of the summation-by-parts identity gives
(twoBlocks Dp)ᵀ H₂ + H₂ twoBlocks Dm = twoBlocks E, so Pᵀ H₂ + H₂ Q = 0, which is the pairing
identity. P - Q = twoBlocks Dp - twoBlocks Dm, and the dissipation form splits over the two
blocks into two nonpositive terms.
-/

open Matrix OMA.S_arxiv_2603_21457 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_21457.main := by
  intro N H Dp Dm a b E L hH hE hdiss H₂ C P Q
  have hH₂ : H₂ = fromBlocks H 0 0 H := rfl
  have hC : C = (1 / 2 : ℝ) • (H₂⁻¹ * fromBlocks (-E) L L (-E)) := rfl
  have hP : P = twoBlocks Dp + C := rfl
  have hQ : Q = twoBlocks Dm + C := rfl
  have htDp : twoBlocks Dp = fromBlocks Dp 0 0 Dp := rfl
  have htDm : twoBlocks Dm = fromBlocks Dm 0 0 Dm := rfl
  have hHt : Hᵀ = H := by
    have h := hH.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hdetH : IsUnit H.det := hH.det_pos.ne'.isUnit
  have hdet : IsUnit H₂.det := by
    rw [hH₂, Matrix.det_fromBlocks_zero₂₁]
    exact hdetH.mul hdetH
  have hH2t : H₂ᵀ = H₂ := by
    rw [hH₂, Matrix.fromBlocks_transpose, hHt, Matrix.transpose_zero]
  have hEt : Eᵀ = E := by
    show (endpoint b b - endpoint a a)ᵀ = endpoint b b - endpoint a a
    rw [Matrix.transpose_sub]
    simp only [endpoint, Matrix.transpose_single]
  have hLt : Lᵀ = -L := by
    show (endpoint b a - endpoint a b)ᵀ = -(endpoint b a - endpoint a b)
    rw [Matrix.transpose_sub, neg_sub]
    simp only [endpoint, Matrix.transpose_single]
  have hBt : (fromBlocks (-E) L L (-E))ᵀ = fromBlocks (-E) (-L) (-L) (-E) := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, hEt, hLt]
  have hHC : H₂ * C = (1 / 2 : ℝ) • fromBlocks (-E) L L (-E) := by
    rw [hC, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hCH : Cᵀ * H₂ = (1 / 2 : ℝ) • fromBlocks (-E) (-L) (-L) (-E) := by
    rw [hC, Matrix.transpose_smul, Matrix.transpose_mul, hBt, Matrix.transpose_nonsing_inv, hH2t,
      Matrix.smul_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hblk1 : (twoBlocks Dp)ᵀ * H₂ + H₂ * twoBlocks Dm = fromBlocks E 0 0 E := by
    rw [htDp, htDm, hH₂, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, ← hE]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hid : Pᵀ * H₂ + H₂ * Q = 0 := by
    have hsplit : Pᵀ * H₂ + H₂ * Q
        = ((twoBlocks Dp)ᵀ * H₂ + H₂ * twoBlocks Dm) + (Cᵀ * H₂ + H₂ * C) := by
      rw [hP, hQ, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      abel
    rw [hsplit, hblk1, hCH, hHC, Matrix.fromBlocks_smul, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_add, Matrix.fromBlocks_add, ← Matrix.fromBlocks_zero]
    congr 1 <;> module
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · have h1 : (P *ᵥ u) ⬝ᵥ (H₂ *ᵥ v) = u ⬝ᵥ ((Pᵀ * H₂) *ᵥ v) := by
      rw [← Matrix.vecMul_transpose P u, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [h1, Matrix.mulVec_mulVec, ← dotProduct_add, ← Matrix.add_mulVec, hid,
      Matrix.zero_mulVec, dotProduct_zero]
  · obtain ⟨u₁, u₂, rfl⟩ : ∃ u₁ u₂ : Fin (N + 1) → ℝ, u = Sum.elim u₁ u₂ :=
      ⟨u ∘ Sum.inl, u ∘ Sum.inr, (Sum.elim_comp_inl_inr u).symm⟩
    intro d
    have hPQ : P - Q = twoBlocks Dp - twoBlocks Dm := add_sub_add_right_eq_sub _ _ _
    refine ⟨congrArg (fun M => Sum.elim u₁ u₂ ⬝ᵥ (H₂ *ᵥ (M *ᵥ Sum.elim u₁ u₂))) hPQ, ?_⟩
    have hsub : twoBlocks Dp - twoBlocks Dm = fromBlocks (Dp - Dm) 0 0 (Dp - Dm) := by
      ext (i | i) (j | j) <;> simp [twoBlocks]
    have hblk : H₂ * fromBlocks (Dp - Dm) 0 0 (Dp - Dm)
        = fromBlocks (H * (Dp - Dm)) 0 0 (H * (Dp - Dm)) := by
      rw [hH₂, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    show Sum.elim u₁ u₂ ⬝ᵥ (H₂ *ᵥ ((twoBlocks Dp - twoBlocks Dm) *ᵥ Sum.elim u₁ u₂)) ≤ 0
    rw [Matrix.mulVec_mulVec, hsub, hblk, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
      sumElim_dotProduct_sumElim]
    exact add_nonpos (hdiss u₁) (hdiss u₂)
