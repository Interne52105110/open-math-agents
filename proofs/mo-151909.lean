import OMAStatements.S_mo_151909
import Mathlib

/-!
Represent the functional by Riesz duality and move the projection across the inner product.
-/

theorem OMA.solution : type_of% @OMA.S_mo_151909.main := by
  intro E _ _ _ H _ Ψ
  obtain ⟨k, hk⟩ := (InnerProductSpace.toDual ℂ H).surjective Ψ
  subst Ψ
  refine ⟨k, ⟨fun _ => rfl, fun f => H.inner_orthogonalProjectionOnto_eq_of_mem_left k f⟩, ?_⟩
  intro y hy
  apply (InnerProductSpace.toDual ℂ H).injective
  exact ContinuousLinearMap.ext fun f => (hy.1 f).symm
