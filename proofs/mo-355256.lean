import OMAStatements.S_mo_355256
import Mathlib

/-!
With k = π / L we have k * L = π and k * (L / 2) = π / 2, which gives the boundary values.
The derivatives of sin (k x) and cos (k x) are computed with the chain rule (HasDerivAt),
twice, and the eigenvalue identities follow by ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL
  dsimp only
  have kL : Real.pi / L * L = Real.pi := div_mul_cancel₀ _ hL.ne'
  have kL2 : Real.pi / L * (L / 2) = Real.pi / 2 := by rw [mul_div_assoc', kL]
  have ds : ∀ y, deriv (fun x => Real.sin (Real.pi / L * x)) y
      = Real.cos (Real.pi / L * y) * (Real.pi / L * 1) := fun y =>
    (((hasDerivAt_id' (x := y)).const_mul (Real.pi / L)).sin).deriv
  have dc : ∀ y, deriv (fun x => Real.cos (Real.pi / L * x)) y
      = -Real.sin (Real.pi / L * y) * (Real.pi / L * 1) := fun y =>
    (((hasDerivAt_id' (x := y)).const_mul (Real.pi / L)).cos).deriv
  have ds' : deriv (fun x => Real.sin (Real.pi / L * x))
      = fun y => Real.cos (Real.pi / L * y) * (Real.pi / L * 1) := funext ds
  have dc' : deriv (fun x => Real.cos (Real.pi / L * x))
      = fun y => -Real.sin (Real.pi / L * y) * (Real.pi / L * 1) := funext dc
  have dds : ∀ y, deriv (fun y => Real.cos (Real.pi / L * y) * (Real.pi / L * 1)) y
      = -Real.sin (Real.pi / L * y) * (Real.pi / L * 1) * (Real.pi / L * 1) := fun y =>
    ((((hasDerivAt_id' (x := y)).const_mul (Real.pi / L)).cos).mul_const (Real.pi / L * 1)).deriv
  have ddc : ∀ y, deriv (fun y => -Real.sin (Real.pi / L * y) * (Real.pi / L * 1)) y
      = -(Real.cos (Real.pi / L * y) * (Real.pi / L * 1)) * (Real.pi / L * 1) := fun y =>
    ((((hasDerivAt_id' (x := y)).const_mul (Real.pi / L)).sin.neg).mul_const
      (Real.pi / L * 1)).deriv
  refine ⟨by simp, by rw [kL, Real.sin_pi], by rw [kL2, Real.sin_pi_div_two],
    by rw [dc]; simp, by rw [dc, kL, Real.sin_pi]; simp, by simp,
    fun x => by rw [ds', dds]; ring, fun x => by rw [dc', ddc]; ring⟩
