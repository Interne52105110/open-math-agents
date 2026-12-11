import OMAStatements.S_mo_61950
import Mathlib

/-!
C is a finite separable extension of R (characteristic zero), the imaginary unit is not
real, an R-algebra map C -> R would send I to a real square root of -1, and the identity
is an R-algebra map C -> C.
-/

theorem OMA.solution : type_of% @OMA.S_mo_61950.main := by
  refine ⟨inferInstance, inferInstance, ?_, ⟨fun f => ?_⟩, ⟨AlgHom.id ℝ ℂ⟩⟩
  · intro h
    obtain ⟨r, hr⟩ := h Complex.I
    rw [Complex.coe_algebraMap] at hr
    have h2 := congrArg Complex.im hr
    rw [Complex.ofReal_im, Complex.I_im] at h2
    exact zero_ne_one h2
  · have h : f Complex.I * f Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    nlinarith [mul_self_nonneg (f Complex.I)]
