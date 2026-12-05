import OMAStatements.S_mo_204685
import Mathlib

/-!
Take u (a, b) = a • 1 + b • B with B the all-ones matrix. Every expression f h - f (g + h) + f g is
symmetric in g, h, so c • (1 ⊗ B) = c • (B ⊗ 1). The Z-linear map φ (A ⊗ C) = A 0 0 * C 0 1
sends the left side to c and the right side to 0, hence c = 0.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_204685.main := by
  obtain ⟨φ, hφ⟩ : ∃ φ : OMA.S_mo_204685.Coeff ⊗[ℤ] OMA.S_mo_204685.Coeff →ₗ[ℤ] ℚ,
      ∀ A C : OMA.S_mo_204685.Coeff, φ (A ⊗ₜ C) = A 0 0 * C 0 1 :=
    ⟨TensorProduct.lift (LinearMap.mk₂ ℤ (fun A C : OMA.S_mo_204685.Coeff => A 0 0 * C 0 1)
      (fun _ _ _ => by rw [Matrix.add_apply, add_mul])
      (fun _ _ _ => by rw [Matrix.smul_apply, smul_mul_assoc])
      (fun _ _ _ => by rw [Matrix.add_apply, mul_add])
      (fun _ _ _ => by rw [Matrix.smul_apply, mul_smul_comm])),
     fun A C => TensorProduct.lift.tmul A C⟩
  let B : OMA.S_mo_204685.Coeff := Matrix.of fun _ _ => (1:ℚ)
  obtain ⟨u, hu1, hu2⟩ : ∃ u : (ℤ × ℤ) →+ OMA.S_mo_204685.Coeff, u (1, 0) = 1 ∧ u (0, 1) = B :=
    ⟨AddMonoidHom.coprod (zmultiplesHom _ 1) (zmultiplesHom _ B), by simp, by simp⟩
  refine ⟨u, ?_⟩
  rintro c hc ⟨f, hf⟩
  have h3 : c • (u (1, 0) ⊗ₜ[ℤ] u (0, 1)) = c • (u (0, 1) ⊗ₜ[ℤ] u (1, 0)) := by
    rw [hf, hf, add_comm ((1:ℤ), (0:ℤ))]
    abel
  rw [hu1, hu2] at h3
  have h4 := congrArg φ h3
  rw [map_smul, map_smul, hφ, hφ, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide)] at h4
  exact hc (by simpa [B] using h4)
