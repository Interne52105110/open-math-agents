import OMAStatements.S_mo_332041
import Mathlib

/-!
Twice the pairing splits into a positive weighted squared distance and a monotone radial term.
-/

theorem OMA.solution : type_of% @OMA.S_mo_332041.main := by
  intro H _ _ p hp u v
  by_cases h : u = v
  · simp [h]
  let a := ‖u‖ ^ (p - 2)
  let b := ‖v‖ ^ (p - 2)
  have hs : 0 < a + b := by
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by exact fun he => h (hu.trans he.symm)
      exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv) _)
    exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hr : 0 ≤ (a - b) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
    rcases le_total ‖v‖ ‖u‖ with hl | hl
    · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg _) hl (sub_nonneg.mpr hp)))
        (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hl 2))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg _) hl (sub_nonneg.mpr hp)))
        (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hl 2))
  have hd := mul_pos hs (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)))
  rw [norm_sub_sq_real] at hd
  have ht : 0 < inner ℝ (a • u - b • v) (u - v) := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u v]
    linarith only [hd, hr]
  exact ⟨ht.le, iff_of_false ht.ne' h⟩
