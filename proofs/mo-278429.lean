import OMAStatements.S_mo_278429
import Mathlib

/-!
(1) The tensor-hom adjunction over `ℕ`, built by hand: restrict `f` to pure tensors one way,
and `TensorProduct.lift` of the bilinear map `LinearMap.mk₂` the other way.
(2) `TensorProduct.equivOfCompatibleSMul ℤ ℕ ℕ M N : M ⊗[ℕ] N ≃ₗ[ℕ] M ⊗[ℤ] N`, which is the
identity on pure tensors.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_278429.main := by
  refine ⟨fun M N L _ _ _ => ?_, fun M N _ _ =>
    ⟨(TensorProduct.equivOfCompatibleSMul ℤ ℕ ℕ M N).toAddEquiv, fun _ _ => rfl⟩⟩
  let Φ : ((M ⊗[ℕ] N) →+ L) → (M →+ (N →+ L)) := fun f =>
    { toFun := fun m =>
        { toFun := fun n => f (m ⊗ₜ n)
          map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
          map_add' := fun a b => by rw [TensorProduct.tmul_add, map_add] }
      map_zero' := by
        ext n
        change f (0 ⊗ₜ n) = 0
        rw [TensorProduct.zero_tmul, map_zero]
      map_add' := fun a b => by
        ext n
        change f ((a + b) ⊗ₜ n) = f (a ⊗ₜ n) + f (b ⊗ₜ n)
        rw [TensorProduct.add_tmul, map_add] }
  let Ψ : (M →+ (N →+ L)) → ((M ⊗[ℕ] N) →+ L) := fun g =>
    (TensorProduct.lift (LinearMap.mk₂ ℕ (fun m n => g m n)
      (fun m₁ m₂ n => by rw [map_add]; rfl)
      (fun c m n => by rw [map_nsmul]; rfl)
      (fun m n₁ n₂ => map_add _ _ _)
      (fun c m n => map_nsmul _ _ _))).toAddMonoidHom
  refine ⟨⟨Φ, Ψ, fun f => ?_, fun g => ?_⟩, fun _ _ _ => rfl⟩
  · refine AddMonoidHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul m n => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · exact AddMonoidHom.ext fun m => AddMonoidHom.ext fun n => rfl
