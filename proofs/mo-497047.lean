import OMAStatements.S_mo_497047
import Mathlib

/-!
A linear automorphism acts by its value at one, and its inverse supplies the inverse unit.
-/

theorem OMA.solution : type_of% @OMA.S_mo_497047.main := by
  intro R _
  have eval (φ : R ≃ₗ[R] R) (x : R) : φ x = x * φ 1 := by
    simpa only [smul_eq_mul, mul_one] using φ.map_smul x (1 : R)
  let u (φ : R ≃ₗ[R] R) : Rˣ :=
    ⟨φ 1, φ.symm 1, (eval φ.symm (φ 1)).symm.trans (φ.symm_apply_apply 1),
      (eval φ (φ.symm 1)).symm.trans (φ.apply_symm_apply 1)⟩
  refine ⟨{ toFun := u
            invFun := fun a => LinearEquiv.smulOfUnit (M := R) a
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_ }, fun _ => rfl⟩
  · intro φ
    ext x
    change φ 1 * x = φ x
    exact (mul_comm _ _).trans (eval φ x).symm
  · intro a
    exact Units.ext (mul_one (a : R))
  · intro φ ψ
    exact Units.ext ((eval φ (ψ 1)).trans (mul_comm _ _))
