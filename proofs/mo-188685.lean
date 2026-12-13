import OMAStatements.S_mo_188685
import Mathlib

/-!
Each substituted variable is homogeneous of degree one. Verify the algebra map identities on the two generators.
-/

open OMA.S_mo_188685 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_188685.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro M d P hp
    unfold matSubst
    simpa only [one_mul] using hp.aeval (n := 1)
      ![C (M 0 0) * X 0 + C (M 0 1) * X 1, C (M 1 0) * X 0 + C (M 1 1) * X 1]
      (by
        intro i
        fin_cases i <;> exact ((isHomogeneous_X R 0).C_mul _).add ((isHomogeneous_X R 1).C_mul _))
  · intro P
    have h : matSubst (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R _ := by
      ext i
      fin_cases i <;> simp [matSubst]
    rw [h]
    rfl
  · intro M N P
    have h : matSubst (M * N) = (matSubst N).comp (matSubst M) := by
      ext i : 1
      fin_cases i <;> simp [matSubst, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [h]
    rfl
