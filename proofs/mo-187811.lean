import OMAStatements.S_mo_187811
import Mathlib

/-!
Differentiate the exponential substitution twice by the chain rule,
then collect the coefficients of the derivatives of the outer function.
-/

theorem OMA.solution : type_of% @OMA.S_mo_187811.main := by
  intro α m h ω w hw hw'
  let u := fun z : ℂ => Complex.exp (-α * z)
  have du (z : ℂ) : HasDerivAt u (u z * -α) z := by
    simpa [u] using ((hasDerivAt_id' z).const_mul (-α)).cexp
  have dy : deriv (fun z => w (u z)) = fun z => deriv w (u z) * (u z * -α) := by
    funext z
    exact ((hw (u z)).hasDerivAt.comp z (du z)).deriv
  intro y z
  have ddy := (((hw' (u z)).hasDerivAt.comp z (du z)).mul
    ((du z).mul_const (-α))).deriv
  change deriv (fun z => deriv w (u z) * (u z * -α)) z = _ at ddy
  dsimp only [y]
  unfold u at dy ddy
  rw [dy, ddy, Function.comp_apply]
  ring
