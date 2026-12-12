import OMAStatements.S_mo_402192
import Mathlib

/-!
Curry on pure tensors. The inverse lifts a biadditive map using integer linearity, and tensor induction proves uniqueness.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_402192.main := by
  intro A B C _ _ _
  let f : (TensorProduct ℤ A B →+ C) → (A →+ (B →+ C)) := fun p =>
    AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => p (a ⊗ₜ[ℤ] b))
      (by intro b c; rw [TensorProduct.tmul_add, map_add]))
      (by intro a b; ext c; change p ((a + b) ⊗ₜ[ℤ] c) = p (a ⊗ₜ[ℤ] c) + p (b ⊗ₜ[ℤ] c); rw [TensorProduct.add_tmul, map_add])
  let g : (A →+ (B →+ C)) → (TensorProduct ℤ A B →+ C) := fun q =>
    (TensorProduct.lift (R := ℤ) (M := A) (N := B)
      (AddMonoidHom.mk' (fun a => (q a).toIntLinearMap)
        (by intro a b; ext c; simp)).toIntLinearMap).toAddMonoidHom
  refine ⟨⟨f, g, ?_, ?_⟩, fun _ _ _ => rfl⟩
  · intro p
    apply AddMonoidHom.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · intro q
    ext a b
    rfl
