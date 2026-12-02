import OMAStatements.S_mo_348073
import Mathlib

/-!
Apply the hypothesis to the shear matrix with rows (1, 1) and (0, 1). It fixes the vector (1, 0),
so its offset is zero. It sends (0, 1) to (1, 1), so injectivity would give (1, 1) = (0, 1),
which is false.
-/

theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  rintro B _ ⟨f, hf, h⟩
  obtain ⟨c, hc⟩ := h !![1, 1; 0, 1] (by rw [Matrix.det_fin_two_of]; norm_num)
  have hx1 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp at h00
  have hx2 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have h00 := congrFun h0 1
    simp at h00
  have e1 : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 0] = ![1, 0] := by
    ext i
    change ∑ j, (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j * (![1, 0] : Fin 2 → ℝ) j
      = (![1, 0] : Fin 2 → ℝ) i
    rw [Fin.sum_univ_two]
    fin_cases i <;> simp
  have e2 : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![0, 1] = ![1, 1] := by
    ext i
    change ∑ j, (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j * (![0, 1] : Fin 2 → ℝ) j
      = (![1, 1] : Fin 2 → ℝ) i
    rw [Fin.sum_univ_two]
    fin_cases i <;> simp
  have h1 := hc ![1, 0] hx1
  have h2 := hc ![0, 1] hx2
  rw [e1] at h1
  have hc0 : c = 0 := by
    have h4 : f ![1, 0] + c = f ![1, 0] + 0 := by
      rw [add_zero]
      exact h1.symm
    exact add_left_cancel h4
  rw [e2, hc0, add_zero] at h2
  have h3 := congrFun (hf h2) 0
  simp at h3
