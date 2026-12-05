import OMAStatements.S_mo_199848
import Mathlib

/-!
The function is affine in each variable: rewrite it as a constant plus a constant multiple of
the variable and use the derivative of the identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_199848.main := by
  intro p b s t x
  refine ⟨by simp [OMA.S_mo_199848.u], ?_, ?_⟩
  · have h := ((hasDerivAt_id' t).const_mul (s * Real.sqrt (1 + p ^ 2))).const_add (p * x + b)
    rw [mul_one] at h
    have e : (fun τ => OMA.S_mo_199848.u p b s τ x) =
        fun τ => p * x + b + s * Real.sqrt (1 + p ^ 2) * τ := by
      funext τ
      simp only [OMA.S_mo_199848.u]
    rw [e]
    exact h
  · have h := ((hasDerivAt_id' x).const_mul p).add_const (b + s * Real.sqrt (1 + p ^ 2) * t)
    rw [mul_one] at h
    have e : (fun y => OMA.S_mo_199848.u p b s t y) =
        fun y => p * y + (b + s * Real.sqrt (1 + p ^ 2) * t) := by
      funext y
      simp only [OMA.S_mo_199848.u]
      ring
    rw [e]
    exact h
