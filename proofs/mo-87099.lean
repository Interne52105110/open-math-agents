import OMAStatements.S_mo_87099
import Mathlib

/-!
`(A Bᵀ)(A Bᵀ)ᵀ = A (Bᵀ B Aᵀ)`. The rectangular identity `Xⁿ charpoly (A C) = X^d charpoly (C A)` with
`C = Bᵀ B Aᵀ`, followed by `charpoly ((Bᵀ B)(Aᵀ A)) = charpoly ((Aᵀ A)(Bᵀ B))`, gives the second claim; evaluating
it at `μ ≠ 0` gives the third.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_87099.main := by
  intro d n A B
  have e1 : (A * Bᵀ) * (A * Bᵀ)ᵀ = A * (Bᵀ * B * Aᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have e2 : Bᵀ * B * Aᵀ * A = (Bᵀ * B) * (Aᵀ * A) := by simp only [Matrix.mul_assoc]
  have h := Matrix.charpoly_mul_comm' A (Bᵀ * B * Aᵀ)
  rw [e2, Matrix.charpoly_mul_comm (Bᵀ * B) (Aᵀ * A), Fintype.card_fin, Fintype.card_fin] at h
  have p2 : Polynomial.X ^ n * ((A * Bᵀ) * (A * Bᵀ)ᵀ).charpoly =
      Polynomial.X ^ d * (Aᵀ * A * (Bᵀ * B)).charpoly := by
    rw [e1]
    exact h
  refine ⟨by rw [e1]; simp only [Matrix.mul_assoc], p2, fun μ hμ => ?_⟩
  have h2 := congrArg (Polynomial.eval μ) p2
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h2
  rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def]
  constructor
  · intro hr
    rw [hr, mul_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero d hμ)
  · intro hr
    rw [hr, mul_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero n hμ)
