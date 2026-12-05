import OMAStatements.S_mo_366629
import Mathlib

/-!
Integration by parts with u s = t - s (derivative -1) and v s = ∫ u in 0..s, x u (derivative x s,
by the fundamental theorem of calculus). Both boundary terms vanish.
-/

theorem OMA.solution : type_of% @OMA.S_mo_366629.main := by
  intro x hx t
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := t)
    (u := fun s => t - s) (u' := fun _ => -1) (v := fun s => ∫ u in (0 : ℝ)..s, x u) (v' := x)
    (fun s _ => (hasDerivAt_id' s).const_sub t)
    (fun s _ => (hx.integral_hasStrictDerivAt 0 s).hasDerivAt)
    intervalIntegrable_const (hx.intervalIntegrable 0 t)
  rw [h]
  simp
