import OMAStatements.S_mo_25494
import Mathlib

/-!
By the fundamental theorem of calculus, the integral of -f equals du b - du a = 0, so the
integral of f is zero. Adding a constant does not change the derivative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_25494.main := by
  intro a b u du f hu hdu hf ha hb
  refine ⟨?_, fun c x => (hu x).add_const c⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdu x) hf.neg
  simp only [ha, hb, sub_zero, intervalIntegral.integral_neg] at h
  exact neg_eq_zero.1 h
