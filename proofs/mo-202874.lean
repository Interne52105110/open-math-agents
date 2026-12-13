import OMAStatements.S_mo_202874
import Mathlib

/-!
Read the diagonal entries of the unitary identity to obtain unit norms.
Multiplication then scales each entry by two factors of norm one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_202874.main := by
  intro N a b U hU ha hb
  have aux (c : Fin N → ℂ) (hc : Matrix.diagonal c ∈ Matrix.unitaryGroup (Fin N) ℂ)
      (i : Fin N) : ‖c i‖ = 1 := by
    have e : star (Matrix.diagonal c) * Matrix.diagonal c = 1 := hc.1
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => ‖M i i‖) e
    simp [Matrix.mul_diagonal, Matrix.star_apply] at h
    nlinarith [norm_nonneg (c i)]
  refine ⟨mul_mem (mul_mem ha hU) hb, ?_⟩
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul, aux a ha, aux b hb,
    one_mul, mul_one]
