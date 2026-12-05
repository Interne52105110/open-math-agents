import OMAStatements.S_mo_348654
import Mathlib

/-!
Every part is a direct computation on the explicit 3x3 rotation matrices: continuity entrywise,
orthogonality and determinant from cos^2 + sin^2 = 1, and commutation by expanding both products.
-/

theorem OMA.solution : type_of% @OMA.S_mo_348654.main := by
  have hcont : ∀ c : ℝ, Continuous fun t : ℝ => OMA.S_mo_348654.axisRotation (t * c) := by
    intro c
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_348654.axisRotation] <;> fun_prop
  have horth : ∀ θ : ℝ, (OMA.S_mo_348654.axisRotation θ).transpose *OMA.S_mo_348654.axisRotation θ = 1 := by
    intro θ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_348654.axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]
  have hdet : ∀ θ : ℝ, (OMA.S_mo_348654.axisRotation θ).det = 1 := by
    intro θ
    simp [OMA.S_mo_348654.axisRotation, Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hcomm : ∀ a b : ℝ, OMA.S_mo_348654.axisRotation a * OMA.S_mo_348654.axisRotation b =
      OMA.S_mo_348654.axisRotation b * OMA.S_mo_348654.axisRotation a := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_348654.axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  intro α β
  refine ⟨hcont α, hcont β, ?_, fun t => ⟨horth _, hdet _, horth _, hdet _, hcomm _ _⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_348654.axisRotation]
