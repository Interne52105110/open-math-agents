import OMAStatements.S_mo_41808
import Mathlib

/-!
By the spectral theorem `M = U diag(λ) U*` with `U* U = 1`, and the eigenvalues of a positive
semidefinite matrix are nonnegative, so `√D √D = diag(λ)`. Over the reals `Uᵀ = U*`, which gives
`X Xᵀ = M` and `S S = M`, and `S = U √D U*` is a conjugate of a nonnegative diagonal matrix.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_41808.main := by
  intro n M hM h U D X S
  have hev : ∀ i, 0 ≤ h.eigenvalues i := fun i => hM.eigenvalues_nonneg i
  have hD0 : 0 ≤ Real.sqrt ∘ h.eigenvalues := fun i => Real.sqrt_nonneg _
  have hUU : (star U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hDD : D * D = Matrix.diagonal h.eigenvalues := by
    change Matrix.diagonal (Real.sqrt ∘ h.eigenvalues) *
      Matrix.diagonal (Real.sqrt ∘ h.eigenvalues) = _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hev i)
  have hDt : Dᵀ = D := Matrix.diagonal_transpose _
  have hUt : (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = (star U : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsp : M = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal h.eigenvalues *
      (star U : Matrix (Fin n) (Fin n) ℝ) := by
    have h0 := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at h0
    exact h0
  have hfin : (U : Matrix (Fin n) (Fin n) ℝ) * D * (D * (star U : Matrix (Fin n) (Fin n) ℝ)) =
      M := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℝ) D D, hDD, ← hsp]
  have hmid : (star U : Matrix (Fin n) (Fin n) ℝ) *
      ((U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ)) =
      D * (star U : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  show X * Xᵀ = M ∧ S.PosSemidef ∧ S * S = M
  refine ⟨?_, ?_, ?_⟩
  · change (U : Matrix (Fin n) (Fin n) ℝ) * D * ((U : Matrix (Fin n) (Fin n) ℝ) * D)ᵀ = M
    rw [Matrix.transpose_mul, hDt, hUt]
    exact hfin
  · change ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (Real.sqrt ∘ h.eigenvalues) *
      (U : Matrix (Fin n) (Fin n) ℝ)ᴴ).PosSemidef
    exact (Matrix.PosSemidef.diagonal hD0).mul_mul_conjTranspose_same _
  · change (U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ) *
      ((U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ)) = M
    rw [Matrix.mul_assoc ((U : Matrix (Fin n) (Fin n) ℝ) * D), hmid]
    exact hfin
