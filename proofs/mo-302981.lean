import OMAStatements.S_mo_302981
import Mathlib

/-!
The kernel of `T` is a closed subspace, hence a Hilbert space, and its inclusion is an isometry
(so its adjoint composed with it is the identity). A map killed by `T` factors uniquely through the
kernel by corestriction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_302981.main := by
  intro 𝕜 _ H K _ _ _ _ _ _ T
  have hcl := ContinuousLinearMap.isClosed_ker T
  have hc : CompleteSpace (T : H →ₗ[𝕜] K).ker := hcl.completeSpace_coe
  refine ⟨(T : H →ₗ[𝕜] K).ker, inferInstance, inferInstance, hc,
    (T : H →ₗ[𝕜] K).ker.subtypeL, ?_, ?_, ?_⟩
  · ext x
    exact x.2
  · ext1 x
    apply ext_inner_right 𝕜
    intro y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rfl
  · intro X _ _ _ f hf
    have hmem : ∀ x, f x ∈ (T : H →ₗ[𝕜] K).ker := fun x => by
      simpa using DFunLike.congr_fun hf x
    refine ⟨f.codRestrict _ hmem, ?_, ?_⟩
    · ext x
      rfl
    · intro g hg
      ext x
      exact DFunLike.congr_fun hg x
