import OMAStatements.S_mo_312486
import Mathlib

/-!
Let N be the span of 1, π the quotient map A → A/N and Φ = id ⊗ π. Right exactness of the tensor
product gives ker Φ = range (id ⊗ ι). The map ψ t = t - μ(t) ⊗ 1 retracts A ⊗ A onto ker μ,
kills range (id ⊗ ι) and commutes with Φ; this gives injectivity and surjectivity of Φ on ker μ.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_312486.main := by
  intro k A _ _ _
  set N : Submodule k A := k ∙ (1 : A) with hN
  set μ : A ⊗[k] A →ₗ[k] A := LinearMap.mul' k A with hμ
  set Φ : A ⊗[k] A →ₗ[k] A ⊗[k] (A ⧸ N) := N.mkQ.lTensor A with hΦ
  set ψ : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
    LinearMap.id - ((TensorProduct.mk k A A).flip 1) ∘ₗ μ with hψ
  have hψapp : ∀ t, ψ t = t - (μ t) ⊗ₜ[k] (1 : A) := fun t => rfl
  have hμt : ∀ a b : A, μ (a ⊗ₜ[k] b) = a * b := fun a b => LinearMap.mul'_apply
  have P1 : ∀ t, μ (ψ t) = 0 := by
    intro t
    rw [hψapp, map_sub, hμt, mul_one, sub_self]
  have P2 : ∀ t, μ t = 0 → ψ t = t := by
    intro t ht
    rw [hψapp, ht, TensorProduct.zero_tmul, sub_zero]
  have P3 : ∀ s : A ⊗[k] N, ψ ((N.subtype.lTensor A) s) = 0 := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a n =>
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp n.property
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, ← hc, hψapp, hμt, mul_smul_comm,
        mul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_self]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  have h1 : N.mkQ 1 = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton_self 1
  have P4 : ∀ t, Φ (ψ t) = Φ t := by
    intro t
    rw [hψapp, map_sub, hΦ, LinearMap.lTensor_tmul, h1, TensorProduct.tmul_zero, sub_zero]
  have hex := lTensor_exact A (LinearMap.exact_subtype_mkQ N) (Submodule.mkQ_surjective N)
  have hsur : Function.Surjective Φ := LinearMap.lTensor_surjective A (Submodule.mkQ_surjective N)
  have hinj : Function.Injective (Φ ∘ₗ (LinearMap.ker μ).subtype) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨s, hs⟩ := (hex x.val).mp hx
    apply Subtype.ext
    rw [Submodule.coe_zero, ← P2 x.val (LinearMap.mem_ker.mp x.property), ← hs, P3]
  have hsurj : Function.Surjective (Φ ∘ₗ (LinearMap.ker μ).subtype) := by
    intro y
    obtain ⟨t, ht⟩ := hsur y
    exact ⟨⟨ψ t, LinearMap.mem_ker.mpr (P1 t)⟩, by
      rw [LinearMap.comp_apply, Submodule.subtype_apply, P4, ht]⟩
  exact ⟨LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun x => rfl⟩
