import OMAStatements.S_mo_313604
import Mathlib

/-!
Match orthonormal bases and extend the resulting isometry to the ambient finite-dimensional space. Invariance then implies constancy.
-/

theorem OMA.solution : type_of% @OMA.S_mo_313604.main := by
  have orbit (n : ℕ) (P Q : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      (h : Module.finrank ℝ P = Module.finrank ℝ Q) :
      ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        Submodule.map U.toLinearMap P = Q := by
    let e := (stdOrthonormalBasis ℝ P).equiv (stdOrthonormalBasis ℝ Q) (finCongr h)
    let L := Q.subtypeₗᵢ.comp e.toLinearIsometry
    let U := LinearIsometryEquiv.ofSurjective L.extend
      (LinearMap.surjective_of_injective (f := L.extend.toLinearMap) L.extend.injective)
    have hu (x : P) : U.toLinearMap x = (e x).val := L.extend_apply x
    refine ⟨U, le_antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [show U.toLinearMap x = _ from hu ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro y hy
      obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (hu x).trans (congrArg Subtype.val hx)⟩
  refine ⟨orbit, ?_⟩
  intro n K h P Q
  obtain ⟨U, hU⟩ := orbit n P.val Q.val (P.property.trans Q.property.symm)
  exact h U P Q hU
