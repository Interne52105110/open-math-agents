import OMAStatements.S_mo_328708
import Mathlib

/-!
Symmetry makes the diagonal pairing real. The cross term vanishes, and the resulting lower bound applied to differences proves injectivity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_328708.main := by
  intro H _ _ D hD
  have he (x : H) : ‖D x + Complex.I • x‖ ^ 2 = ‖D x‖ ^ 2 + ‖x‖ ^ 2 := by
    have h := inner_im_symm (𝕜 := ℂ) (D x) x
    rw [← hD] at h
    change (inner ℂ (D x) x).im = -(inner ℂ (D x) x).im at h
    have hz : (inner ℂ (D x) x).im = 0 := by linarith
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_I, one_mul]
    simp [hz]
  have hl (x : H) : ‖x‖ ≤ ‖D x + Complex.I • x‖ := by
    nlinarith [he x, sq_nonneg ‖D x‖, norm_nonneg (D x + Complex.I • x)]
  refine ⟨he, hl, ?_⟩
  intro x y h
  change D x + Complex.I • x = D y + Complex.I • y at h
  have ht := hl (x - y)
  rw [map_sub, smul_sub, sub_add_sub_comm, h, sub_self, norm_zero] at ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ht)
