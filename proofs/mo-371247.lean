import OMAStatements.S_mo_371247
import Mathlib

/-!
Test the representation on the differential of sine at zero.
Its coefficient is one there, whereas the kernel integrates to zero.
-/

open OMA.S_mo_371247 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371247.main) := by
  rintro ⟨γ, hz, h⟩
  have he : ∀ x, laplace (deriv Real.sin) x = 1 * deriv Real.sin x := by
    intro x
    simp [laplace, Real.deriv_sin]
  have ht := h Real.sin 1 Real.contDiff_sin Real.sin_periodic one_pos he 0
  have hi : applyKernel γ (deriv Real.sin) 0 = 0 := by
    unfold applyKernel
    calc
      _ = ∫ _x in fiber 0, (0 : ℝ) := by
        apply MeasureTheory.setIntegral_congr_fun (measurableSet_Ioo)
        intro x hx
        simp [hz 0 x hx]
      _ = 0 := by simp
  rw [hi] at ht
  simp at ht
