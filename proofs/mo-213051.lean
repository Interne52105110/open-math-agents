import OMAStatements.S_mo_213051
import Mathlib

/-!
Surjectivity of the Galois map. For a, b in H, a ⊗ b = Φ ((Δ ⊗ id) (Δ a)) where
Φ (t ⊗ w) = t * (1 ⊗ S(w) b). By coassociativity, Φ ∘ assoc⁻¹ = id ⊗ (m ∘ (id ⊗ S)) (·) b,
and the antipode and counit axioms give a ⊗ b. Each Φ (Δ u ⊗ v) lies in the span.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_213051.main := by
  intro k H _ _ _
  rw [eq_top_iff]
  rintro x -
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul a b =>
    let f : H →ₗ[k] H ⊗[k] H :=
      (TensorProduct.mk k H H 1) ∘ₗ (LinearMap.mulRight k b) ∘ₗ HopfAlgebra.antipode k
    let Φ : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
      TensorProduct.lift ((LinearMap.mul k (H ⊗[k] H)).compl₂ f)
    let g : H ⊗[k] H →ₗ[k] H :=
      (LinearMap.mulRight k b) ∘ₗ (LinearMap.mul' k H) ∘ₗ
        (LinearMap.lTensor H (HopfAlgebra.antipode k))
    have hΦ : Φ = (LinearMap.lTensor H g) ∘ₗ (TensorProduct.assoc k H H H).toLinearMap := by
      refine TensorProduct.ext_threefold fun u v w => ?_
      simp [Φ, f, g, mul_assoc]
    have hg : g ∘ₗ Coalgebra.comul = (LinearMap.toSpanSingleton k H b) ∘ₗ Coalgebra.counit := by
      refine LinearMap.ext fun y => ?_
      simp only [g, LinearMap.comp_apply, HopfAlgebra.mul_antipode_lTensor_comul_apply,
        LinearMap.mulRight_apply, LinearMap.toSpanSingleton_apply, Algebra.smul_def]
    have key : ∀ z : H ⊗[k] H, Φ (LinearMap.rTensor H Coalgebra.comul z) ∈
        Submodule.span k {z : H ⊗[k] H | ∃ a b : H,
          z = Coalgebra.comul a * (1 ⊗ₜ[k] b)} := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
      | tmul u v =>
        apply Submodule.subset_span
        refine ⟨u, HopfAlgebra.antipode k v * b, ?_⟩
        simp [Φ, f]
    have claim : Φ (LinearMap.rTensor H Coalgebra.comul (Coalgebra.comul a)) = a ⊗ₜ[k] b := by
      rw [hΦ, LinearMap.comp_apply, LinearEquiv.coe_coe, Coalgebra.coassoc_apply,
        ← LinearMap.lTensor_comp_apply, hg, LinearMap.lTensor_comp_apply,
        Coalgebra.lTensor_counit_comul, LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply,
        one_smul]
    rw [← claim]
    exact key _
