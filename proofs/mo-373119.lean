import OMAStatements.S_mo_373119
import Mathlib

/-!
Apply Parseval to the Riesz representative in the transported basis, then rewrite both integrands pointwise.
-/

open OMA.S_mo_373119 in
theorem OMA.solution : type_of% @OMA.S_mo_373119.main := by
  have h (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E) (α : E →L[ℝ] ℝ) :
      ∑ i : Fin n, (α (U (EuclideanSpace.single i (1 : ℝ)))) ^ 2 = ‖α‖ ^ 2 := by
    simpa only [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply,
      InnerProductSpace.toDual_symm_apply, LinearIsometryEquiv.norm_map] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).map U).sum_sq_inner_left
        ((InnerProductSpace.toDual ℝ E).symm α)
  refine ⟨h, ?_⟩
  intro n Ω E _ μ _ _ _ U α
  simp_rw [h n E]
