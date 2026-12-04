import OMAStatements.S_mo_86419
import Mathlib

/-!
Evaluation of functionals gives a linear map `(V →ₗ ℝ) → (V → ℝ)` into a commutative algebra,
which extends to an algebra map `φ` on the symmetric algebra. Then `E` is defined pointwise in
`a : V` as the tensor lift of the bilinear map `(s, ω) ↦ φ s a • ω`, and `φ` sends a product of
generators to the pointwise product of the functionals.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_86419.main := by
  intro V W _ _ _ _
  let f : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun x a => x a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨φ, hφ⟩ : ∃ φ : SymmetricAlgebra ℝ (V →ₗ[ℝ] ℝ) →ₐ[ℝ] (V → ℝ),
      ∀ x a, φ (SymmetricAlgebra.ι ℝ _ x) a = x a :=
    ⟨SymmetricAlgebra.lift f, fun x a => congrFun (SymmetricAlgebra.lift_ι_apply f x) a⟩
  refine ⟨LinearMap.pi fun a : V => TensorProduct.lift
    ((LinearMap.lsmul ℝ W).comp ((LinearMap.proj a).comp φ.toLinearMap)), fun i x ω a => ?_⟩
  have h1 : φ (∏ k, SymmetricAlgebra.ι ℝ _ (x k)) a = ∏ k, x k a := by
    rw [map_prod, Finset.prod_apply]
    exact Finset.prod_congr rfl fun k _ => hφ (x k) a
  show φ (∏ k, SymmetricAlgebra.ι ℝ _ (x k)) a • ω = _
  rw [h1]
