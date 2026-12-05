import OMAStatements.S_mo_69588
import Mathlib

/-!
If x = J arctan x with J ≤ 0, then x^2 = J (x arctan x), and x arctan x ≥ 0 since arctan has the
sign of x, so x^2 ≤ 0 and x = 0. Conversely arctan 0 = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    have hxa : 0 ≤ x * Real.arctan x := by
      rcases le_total 0 x with hx | hx
      · exact mul_nonneg hx (Real.arctan_nonneg.2 hx)
      · have ha : Real.arctan x ≤ 0 :=
          le_of_not_gt (fun h' => absurd (Real.arctan_pos.1 h') (not_lt.2 hx))
        exact mul_nonneg_of_nonpos_of_nonpos hx ha
    have hx2 : x ^ 2 = J * (x * Real.arctan x) := by linear_combination (-x) * h
    have hle : x ^ 2 ≤ 0 := by nlinarith [mul_nonneg (neg_nonneg.2 hJ) hxa]
    have h0 : x ^ 2 = 0 := le_antisymm hle (sq_nonneg x)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
  · rintro rfl
    simp
