import OMAStatements.S_mo_182256
import Mathlib

/-!
The rows of A * B are the rows of A multiplied on the right by B, and a linear map sends the
convex hull of a set to the convex hull of its image (and 0 to 0); this gives the first claim.
The second is the adjoint identity (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (v ᵥ* M). The third applies the first
to M * M⁻¹ = 1 and the row identity to M⁻¹ * M = 1.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_182256.main := by
  intro d M N
  have hrow : ∀ A B : Matrix (Fin d) (Fin d) ℝ, (A * B).row = fun i => A.row i ᵥ* B :=
    fun _ _ => rfl
  have part1 : ∀ A B : Matrix (Fin d) (Fin d) ℝ, OMA.S_mo_182256.rowSimplex (A * B) =
      B.vecMulLinear '' OMA.S_mo_182256.rowSimplex A := by
    intro A B
    unfold OMA.S_mo_182256.rowSimplex
    rw [LinearMap.image_convexHull, Set.image_insert_eq, map_zero, ← Set.range_comp]
    exact congrArg (fun s => convexHull ℝ (insert 0 (Set.range s))) (hrow A B)
  refine ⟨part1 M N, ?_, ?_⟩
  · intro u v
    rw [Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_transpose,
      dotProduct_comm, Matrix.dotProduct_mulVec]
    exact dotProduct_comm _ _
  · intro hdet
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    refine ⟨?_, ?_⟩
    · rw [← part1, Matrix.mul_nonsing_inv (A := M) hu]
    · intro i
      rw [Matrix.vecMulLinear_apply, ← Matrix.nonsing_inv_mul (A := M) hu, hrow]
