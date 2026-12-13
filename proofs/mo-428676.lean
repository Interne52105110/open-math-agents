import OMAStatements.S_mo_428676
import Mathlib

/-!
An automorphism records precisely a stabilizing element with its inverse.
For a free action the orbit functor is faithful, full by the orbit relation,
and surjective on objects.
-/

open OMA.S_mo_428676 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_428676.main := by
  intro G X _ _
  let obj (x : X) : ActionGroupoid G X := ⟨x⟩
  let val {x y : ActionGroupoid G X} (f : x ⟶ y) : {g : G // g • x.obj = y.obj} := f
  let e (x : X) : Aut (obj x) ≃* MulAction.stabilizer G x :=
    { toFun := fun f => ⟨(val f.hom).val, (val f.hom).property⟩
      invFun := fun g =>
        { hom := (⟨g.val, g.property⟩ : {k : G // k • x = x})
          inv := (⟨g.val⁻¹, (g⁻¹).property⟩ : {k : G // k • x = x})
          hom_inv_id := Subtype.ext (inv_mul_cancel g.val)
          inv_hom_id := Subtype.ext (mul_inv_cancel g.val) }
      left_inv := fun _ => Iso.ext rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨fun x => ⟨e x⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h g x hg
    have hs : Subsingleton (MulAction.stabilizer G x) :=
      (e x).toEquiv.surjective.subsingleton
    exact congrArg Subtype.val (hs.elim (⟨g, hg⟩ : MulAction.stabilizer G x) 1)
  · intro h x
    constructor
    intro f g
    apply (e x).injective
    apply Subtype.ext
    exact (h _ x (e x f).property).trans (h _ x (e x g).property).symm
  · intro h
    let q (x : X) := Quotient.mk (MulAction.orbitRel G X) x
    let F : ActionGroupoid G X ⥤ Discrete (MulAction.orbitRel.Quotient G X) :=
      { obj := fun x => ⟨q x.obj⟩
        map := fun {x y} f => eqToHom (congrArg Discrete.mk
          (show q x.obj = q y.obj by
            symm
            apply Quotient.sound
            exact ⟨(val f).val, (val f).property⟩))
        map_id := by intros; apply Subsingleton.elim
        map_comp := by intros; apply Subsingleton.elim }
    have ff : F.Faithful := by
      constructor
      intro x y f g _
      have hh : (val g).val⁻¹ * (val f).val = 1 := by
        apply h _ x.obj
        rw [mul_smul, inv_smul_eq_iff]
        exact (val f).property.trans (val g).property.symm
      exact Subtype.ext (inv_mul_eq_one.mp hh).symm
    have fu : F.Full := by
      constructor
      intro x y f
      have hh : q y.obj = q x.obj := (Discrete.eq_of_hom f).symm
      obtain ⟨g, hg⟩ := Quotient.exact hh
      exact ⟨(⟨g, hg⟩ : {k : G // k • x.obj = y.obj}), Subsingleton.elim _ _⟩
    have fs : F.EssSurj := by
      constructor
      rintro ⟨z⟩
      induction z using Quotient.inductionOn with
      | _ x => exact ⟨obj x, ⟨Iso.refl _⟩⟩
    have : F.IsEquivalence := ⟨ff, fu, fs⟩
    exact ⟨F.asEquivalence⟩
