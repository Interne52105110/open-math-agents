import OMAStatements.S_mo_504339
import Mathlib

/-!
Curried Yoneda lemma: for a presheaf F and an object X, the map
ULift (F.obj X) → (yoneda.obj X.unop ⟶ F) given by the inverse of yonedaEquiv is a bijection,
natural in X (yonedaEquiv_symm_map) and in F (yonedaEquiv_symm_naturality_right).
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_504339.main := by
  intro C _
  refine ⟨NatIso.ofComponents (fun F => NatIso.ofComponents
    (fun X => Equiv.toIso (yonedaEquiv.trans Equiv.ulift.symm).symm) ?_) ?_⟩
  · intro X Y f
    ext x
    exact yonedaEquiv_symm_map f x.down
  · intro F G α
    ext X x
    exact (yonedaEquiv_symm_naturality_right _ α x.down).symm
