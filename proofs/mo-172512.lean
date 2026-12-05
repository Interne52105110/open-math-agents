import OMAStatements.S_mo_172512
import Mathlib

/-!
By right exactness of the tensor product, the range of the juxtaposed map is the sum of the
images of `range f ⊗ V` and `U ⊗ range g`, so `Q ≃ M ⊗ N` (`quotientTensorQuotientEquiv`),
which gives the first claim. The annihilators of `M` and `N` kill `M ⊗ N`. Finally a surjection
`N → R` gives a surjection `M ⊗ N → M ⊗ R ≃ M`, so the annihilator of `M ⊗ N` kills `M`.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_172512.main := by
  intro R _ _ m n _ A U V f g B M N Q
  have hS : LinearMap.range B =
      LinearMap.range (TensorProduct.map (LinearMap.range f).subtype LinearMap.id) ⊔
        LinearMap.range (TensorProduct.map LinearMap.id (LinearMap.range g).subtype) := by
    show LinearMap.range ((f.rTensor V).coprod (g.lTensor U)) = _
    rw [LinearMap.range_coprod, LinearMap.rTensor_range, LinearMap.lTensor_range]
    rfl
  let eQ : Q ≃ₗ[R] M ⊗[R] N := (Submodule.quotEquivOfEq _ _ hS).trans
    (TensorProduct.quotientTensorQuotientEquiv (LinearMap.range f) (LinearMap.range g)).symm
  have hAnnQ : Module.annihilator R Q = Module.annihilator R (M ⊗[R] N) := eQ.annihilator_eq
  have hM : Module.annihilator R M ≤ Module.annihilator R (M ⊗[R] N) := by
    intro r hr
    rw [Module.mem_annihilator] at hr ⊢
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact smul_zero r
    | tmul a c => rw [TensorProduct.smul_tmul', hr, TensorProduct.zero_tmul]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  have hN : Module.annihilator R N ≤ Module.annihilator R (M ⊗[R] N) := by
    intro r hr
    rw [Module.mem_annihilator] at hr ⊢
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact smul_zero r
    | tmul a c => rw [← TensorProduct.tmul_smul, hr, TensorProduct.tmul_zero]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  refine ⟨hAnnQ, ?_, ?_⟩
  · rw [hAnnQ]
    exact sup_le hM hN
  · rintro ⟨q, hq⟩
    apply le_antisymm
    · rw [hAnnQ]
      exact ((TensorProduct.rid R M).toLinearMap ∘ₗ q.lTensor M).annihilator_le_of_surjective
        ((TensorProduct.rid R M).surjective.comp (LinearMap.lTensor_surjective M hq))
    · rw [hAnnQ]
      exact hM
