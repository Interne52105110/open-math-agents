import OMAStatements.S_mo_361175
import Mathlib

/-!
Induction on the list. The empty case is the identity map. In the cons case, contract the
bond leg with the next chain through `D`, then turn the covector-vector pair into a map
with `dualTensorHom`.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_361175.main := by
  intro A t
  induction t generalizing A with
  | nil =>
    exact ⟨(LinearMap.id : (A →ₗ[ℝ] ℝ) →ₗ[ℝ] A →ₗ[ℝ] ℝ), fun _ _ => rfl⟩
  | cons s t ih =>
    obtain ⟨D, hD⟩ := ih s.2
    have key : ∃ C : (((A →ₗ[ℝ] ℝ) ⊗[ℝ] (s.1 ⊗[ℝ] s.2)) ⊗[ℝ] (OMA.S_mo_361175.chain s.2 t))
        →ₗ[ℝ] A →ₗ[ℝ] (s.1 ⊗[ℝ] OMA.S_mo_361175.physical t),
        ∀ (f : A →ₗ[ℝ] ℝ) (x : s.1) (b : s.2) (z : OMA.S_mo_361175.chain s.2 t) (a : A),
          C ((f ⊗ₜ[ℝ] (x ⊗ₜ[ℝ] b)) ⊗ₜ[ℝ] z) a = f a • (x ⊗ₜ[ℝ] D z b) := by
      refine ⟨(dualTensorHom ℝ A (s.1 ⊗[ℝ] OMA.S_mo_361175.physical t))
          ∘ₗ (LinearMap.lTensor (A →ₗ[ℝ] ℝ) (LinearMap.lTensor s.1 (TensorProduct.lift D.flip)))
          ∘ₗ (LinearMap.lTensor (A →ₗ[ℝ] ℝ) (TensorProduct.assoc ℝ s.1 s.2 _).toLinearMap)
          ∘ₗ (TensorProduct.assoc ℝ (A →ₗ[ℝ] ℝ) (s.1 ⊗[ℝ] s.2) _).toLinearMap, ?_⟩
      intro f x b z a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
        LinearMap.lTensor_tmul, TensorProduct.lift.tmul, LinearMap.flip_apply]
      exact dualTensorHom_apply f a _
    obtain ⟨C, hC⟩ := key
    exact ⟨C, D, hD, hC⟩
