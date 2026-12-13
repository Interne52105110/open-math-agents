import OMAStatements.S_mo_429437
import Mathlib

/-!
Evaluate a functor at the unique object and its idempotent. In reverse,
map the two arrows to the identity and the specified endomorphism.
-/

open OMA.S_mo_429437 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_429437.main := by
  intro D _
  let o := SingleObj.star IdemMon
  let t : o ⟶ o := IdemMon.idem
  let build (X : D) (e : X ⟶ X) (h : e ≫ e = e) : Idem ⥤ D :=
    { obj := fun _ => X
      map := fun f => match (f : IdemMon) with
        | .one => 𝟙 X
        | .idem => e
      map_id := fun _ => rfl
      map_comp := by
        intro _ _ _ a b
        change IdemMon at a b
        cases a <;> cases b
        · exact (Category.id_comp _).symm
        · exact (Category.id_comp _).symm
        · exact (Category.comp_id _).symm
        · exact h.symm }
  refine ⟨{
    toFun := fun F => ⟨F.obj o, F.map t, (F.map_comp t t).symm⟩
    invFun := fun p => build p.1 p.2.val p.2.property
    left_inv := ?_
    right_inv := fun _ => rfl }⟩
  intro F
  refine CategoryTheory.Functor.ext (fun x => by cases x; rfl) ?_
  intro x y f
  cases x
  cases y
  rw [eqToHom_refl, Category.id_comp]
  refine Eq.trans ?_ (Category.comp_id (F.map f)).symm
  have hm (a : IdemMon) :
      (build (F.obj o) (F.map t) (F.map_comp t t).symm).map (X := o) (Y := o) a =
        F.map (X := o) (Y := o) a := by
    cases a
    · exact (F.map_id o).symm
    · rfl
  exact hm f
