import OMAStatements.S_mo_351559
import Mathlib

/-!
The monoidal structure of the skeleton is the one transported along the equivalence with `C`.
The transported structure of a symmetric monoidal category is symmetric, and the equivalence
functor back to `C` is braided for it. The skeleton is skeletal, and the two identities on
objects hold because tensor products of isomorphic objects are isomorphic.
-/

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_351559.main := by
  intro C _ _ _
  refine ⟨Monoidal.Transported.instSymmetricCategory (skeletonEquivalence C).symm, ⟨?_⟩,
    skeleton_skeletal C, ?_, ?_⟩
  · refine { braided := ?_ }
    intro X Y
    have h1 : (skeletonEquivalence C).functor.map (β_ X Y).hom =
        ((Functor.Monoidal.μIso (skeletonEquivalence C).functor X Y).symm ≪≫
          β_ ((skeletonEquivalence C).functor.obj X) ((skeletonEquivalence C).functor.obj Y) ≪≫
          Functor.Monoidal.μIso (skeletonEquivalence C).functor Y X).hom :=
      Functor.map_preimage _ _
    rw [h1]
    simp
  · intro X Y
    exact Skeleton.toSkeleton_tensorObj X Y
  · exact Skeleton.one_eq.symm
