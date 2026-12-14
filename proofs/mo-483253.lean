import OMAStatements.S_mo_483253
import Mathlib

/-!
Transport the adjoint projection along a dual space equivalence. Evaluation embeds
each original summand into the algebraic dual of its corresponding summand.
Apply this construction again with the reflexivity equivalence.
-/

open OMA.S_mo_483253 in
theorem OMA.solution : type_of% @OMA.S_mo_483253.main := by
  have transfer (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (e : F ≃L[ℝ] StrongDual ℝ E)
      (h : Decomposable E) : Decomposable F := by
    obtain ⟨P, hp, hr, hk⟩ := h
    have pp (x : E) : P (P x) = P x := DFunLike.congr_fun hp x
    let A : StrongDual ℝ E →L[ℝ] StrongDual ℝ E :=
      (ContinuousLinearMap.compL ℝ E E ℝ).flip P
    let Q : F →L[ℝ] F :=
      e.symm.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)
    have adj (y : F) (x : E) : e (Q y) x = e y (P x) := by
      change e (e.symm (A (e y))) x = _
      rw [e.apply_symm_apply]
      rfl
    have qq (y : F) : Q (Q y) = Q y := by
      apply e.injective
      apply ContinuousLinearMap.ext
      intro x
      rw [adj, adj, pp, adj]
    have separate (S : Submodule ℝ E) (T : Submodule ℝ F)
        (hs : ¬ FiniteDimensional ℝ S)
        (ht : ∀ x ∈ S, (∀ y ∈ T, e y x = 0) → x = 0) :
        ¬ FiniteDimensional ℝ T := by
      intro hfin
      let L : S →ₗ[ℝ] (T →ₗ[ℝ] ℝ) :=
        { toFun := fun x =>
            { toFun := fun y => e y.val x.val
              map_add' := by
                intro y z
                change e (y.val + z.val) x.val = _
                rw [map_add]
                rfl
              map_smul' := by
                intro r y
                change e (r • y.val) x.val = _
                rw [map_smul]
                rfl }
          map_add' := by
            intro x z
            apply LinearMap.ext
            intro y
            exact map_add (e y.val) x.val z.val
          map_smul' := by
            intro r x
            apply LinearMap.ext
            intro y
            exact map_smul (e y.val) r x.val }
      apply hs
      apply FiniteDimensional.of_injective L
      intro x z hx
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply ht _ (S.sub_mem x.property z.property)
      intro y hy
      rw [map_sub, sub_eq_zero]
      exact DFunLike.congr_fun hx (⟨y, hy⟩ : T)
    have detect (x : E) (hx : ∀ y, e y x = 0) : x = 0 := by
      apply (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).injective
      apply ContinuousLinearMap.ext
      intro f
      obtain ⟨y, rfl⟩ := e.surjective f
      exact (hx y).trans (map_zero (e y)).symm
    refine ⟨Q, ContinuousLinearMap.ext qq, separate _ _ hr ?_, separate _ _ hk ?_⟩
    · rintro x ⟨z, rfl⟩ hx
      apply detect
      intro y
      have hy := hx (Q y) ⟨y, rfl⟩
      change e (Q y) (P z) = 0 at hy
      rw [adj, pp] at hy
      exact hy
    · intro x hx hzero
      change P x = 0 at hx
      apply detect
      intro y
      have hy := hzero (y - Q y) (by
        change Q (y - Q y) = 0
        rw [map_sub, qq, sub_self])
      rw [map_sub, sub_apply, adj, hx, map_zero, sub_zero] at hy
      exact hy
  intro X _ _ h
  exact ⟨transfer X _ (ContinuousLinearEquiv.refl ℝ _),
    transfer _ X (LinearIsometryEquiv.ofSurjective
      (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)) h).toContinuousLinearEquiv⟩
