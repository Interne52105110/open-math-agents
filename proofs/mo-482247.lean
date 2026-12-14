import OMAStatements.S_mo_482247
import Mathlib

/-!
Evaluate both forms in a fixed basis and divide by the Gram determinant.
Changing basis contributes the same two determinant factors to both sides.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_482247.main := by
  intro k V _ _ _ _ n hn B hB
  let a := Module.finBasisOfFinrankEq k V hn
  let d := (LinearMap.BilinForm.toMatrix a B).det
  have hd : d ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero a).mp hB
  let e : (V [⋀^Fin n]→ₗ[k] k) ≃ₗ[k] k :=
    { toFun := fun f => f a
      invFun := fun x => x • a.det
      left_inv := fun f => (f.eq_smul_basis_det a).symm
      right_inv := by intro x; change x * a.det a = x; rw [a.det_self, mul_one]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let s : k ≃ₗ[k] k :=
    { toFun := fun x => x / d
      invFun := fun x => x * d
      left_inv := fun x => div_mul_cancel₀ x hd
      right_inv := fun x => mul_div_cancel_right₀ x hd
      map_add' := fun x y => add_div x y d
      map_smul' := fun x y => mul_div_assoc x y d }
  refine ⟨((TensorProduct.congr e e).trans (TensorProduct.lid k k)).trans s, ?_⟩
  intro b f g
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.lid_tmul]
  change f a * g a / d = _
  have ev (w : V [⋀^Fin n]→ₗ[k] k) : w b = w a * (a.toMatrix b).det :=
    congrArg (fun z : V [⋀^Fin n]→ₗ[k] k => z b) (w.eq_smul_basis_det a)
  rw [div_eq_div_iff hd ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB),
    ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix a b B, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, ev f, ev g]
  unfold d
  ring
