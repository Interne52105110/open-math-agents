import OMAStatements.S_arxiv_2303_09708
import Mathlib

/-!
With l = 1 + 2 cos (pi / n), C * R is the upper unipotent matrix [1, 1; 0, 1], which commutes with
A n = [1, l; 0, 1]. Both R * A n * R⁻¹ and C⁻¹ * A n * C equal [1, 0; -l, 1]. We check these by
direct entrywise computation of the underlying 2 by 2 matrices.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_09708.main := by
  intro n _
  have hA : ((OMA.S_arxiv_2303_09708.A n : Matrix (Fin 2) (Fin 2) ℝ)) =
      !![1, 1 + 2 * Real.cos (Real.pi / n); 0, 1] := rfl
  have hC : ((OMA.S_arxiv_2303_09708.C : Matrix (Fin 2) (Fin 2) ℝ)) = !![-1, 1; -1, 0] := rfl
  have hR : ((OMA.S_arxiv_2303_09708.R : Matrix (Fin 2) (Fin 2) ℝ)) = !![0, -1; 1, 0] := rfl
  refine ⟨?_, ?_⟩
  · show OMA.S_arxiv_2303_09708.A n * (OMA.S_arxiv_2303_09708.C * OMA.S_arxiv_2303_09708.R) =
      (OMA.S_arxiv_2303_09708.C * OMA.S_arxiv_2303_09708.R) * OMA.S_arxiv_2303_09708.A n
    apply Matrix.SpecialLinearGroup.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, hA, hC, hR, Matrix.mul_fin_two]
    intro i j
    fin_cases i <;> fin_cases j
    all_goals simp
    all_goals ring
  · apply Matrix.SpecialLinearGroup.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hA, hC, hR,
      Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
    intro i j
    fin_cases i <;> fin_cases j
    all_goals simp
    all_goals ring
