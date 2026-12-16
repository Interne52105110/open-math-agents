import OMAStatements.S_mo_344466
import Mathlib

/-!
At parameter zero the constant one solves the equation.
Its weighted squared norm is an integrable Gaussian.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344466.main) := by
  intro h
  have he := h 0 (fun _ => 1) (by
    refine ⟨analyticOnNhd_const, ?_⟩
    have hi := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := 1) (by simp) 0 (0 : ℂ)).norm
    simpa [Complex.norm_exp, ← Complex.ofReal_pow] using hi) (by
      intro z
      simp)
  have he0 := congrFun he 0
  exact one_ne_zero he0
