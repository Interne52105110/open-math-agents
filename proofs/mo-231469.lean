import OMAStatements.S_mo_231469
import Mathlib

/-!
The squared amplitude is identically 1/2, so the integral over the unit interval is 1/2,
which is not 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231469.main := by
  have hx : (fun x => (OMA.S_mo_231469.h x) ^ 2) = fun _ => (1 / 2 : ℝ) := by
    funext x
    unfold OMA.S_mo_231469.h
    split_ifs
    · rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    · rw [neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hI : (∫ x in (0 : ℝ)..1, (OMA.S_mo_231469.h x) ^ 2) = 1 / 2 := by
    rw [hx, intervalIntegral.integral_const]
    norm_num
  exact ⟨hI, by rw [hI]; norm_num⟩
