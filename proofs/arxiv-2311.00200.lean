import OMAStatements.S_arxiv_2311_00200
import Mathlib

/-!
Colimits in a functor category to types are detected objectwise (`evaluationJointlyReflectsColimits`).
At each object the square is the square of subsets A ∩ B, A, B, A ∪ B, which is a bicartesian square
in the lattice of subsets, hence a pushout of types by `Types.isPushout_of_bicartSq`. This copies the
proof of `SSet.Subcomplex.BicartSq.isPushout`.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_00200.main := by
  intro C _ X A B
  exact
    { w := rfl
      isColimit' :=
        ⟨evaluationJointlyReflectsColimits _
          (fun n ↦ (PushoutCocone.isColimitMapCoconeEquiv _ _).2 (by
            have h : Lattice.BicartSq ((A ⊓ B).obj n) (A.obj n) (B.obj n) ((A ⊔ B).obj n) :=
              { sup_eq := rfl
                inf_eq := rfl }
            exact (Types.isPushout_of_bicartSq h).isColimit))⟩ }
