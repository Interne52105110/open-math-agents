import OMAStatements.S_mo_4721
import Mathlib

/-!
By cyclicity of the trace, `trace (Sᴴ * A * S) = trace (A * (S * Sᴴ))`. So it suffices to see that
the positive definite matrices are exactly the matrices `S * Sᴴ` with `S` invertible.
If `S` is a unit then `S * Sᴴ` is positive definite (`vecMul` of `S` is injective). Conversely a
positive definite `B` is strictly positive in the C*-algebra order, hence `B = yᴴ * y` with `y`
a unit, and we take `S = yᴴ`. The hypothesis that `H` consists of Hermitian matrices is not used.
-/

open Matrix in
open scoped ComplexOrder MatrixOrder in
theorem OMA.solution : type_of% @OMA.S_mo_4721.main := by
  intro n H _
  have key : ∀ S A : Matrix (Fin n) (Fin n) ℂ, (Sᴴ * A * S).trace = (A * (S * Sᴴ)).trace := by
    intro S A
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  constructor
  · rintro ⟨B, hB, hH⟩
    obtain ⟨y, hy, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
      hB.isStrictlyPositive
    refine ⟨yᴴ, (Matrix.isUnit_conjTranspose y).mpr hy, fun A hA => ?_⟩
    rw [key, Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
    exact hH A hA
  · rintro ⟨S, hS, hH⟩
    refine ⟨S * Sᴴ, Matrix.PosDef.mul_conjTranspose_self S
      (Matrix.vecMul_injective_iff_isUnit.mpr hS), fun A hA => ?_⟩
    rw [← key]
    exact hH A hA
