import OMAStatements.S_mo_268068
import Mathlib

/-!
The statement is false: `SectionFamily` uses structure maps `C(f) ⋙ T_j ⟶ T_i`, while a
functor out of the Grothendieck construction gives maps `T_i ⟶ C(f) ⋙ T_j`.
Counterexample: `J` the walking arrow `0 ⟶ 1`, both fibres the thin category `False ⟶ True`,
`C(f)` constant at `False`, and `D` thin with two objects up to isomorphism (a thin category
on `ULift (Unit → Prop)`). Every two objects of the Grothendieck construction are comparable,
so every two functors from it to `D` are comparable. But there are two sections with no
morphism in either direction. Comparability transports along an equivalence.
-/

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268068.main) := by
  intro h
  let instJ : CategoryTheory.SmallCategory (ULift Bool) :=
    { Hom := fun a b => ULift (PLift (a.down = true → b.down = true))
      id := fun _ => ULift.up (PLift.up id)
      comp := fun f g => ULift.up (PLift.up (fun x => g.down.down (f.down.down x)))
      id_comp := fun _ => rfl
      comp_id := fun _ => rfl
      assoc := fun _ _ _ => rfl }
  let instE : CategoryTheory.Category (ULift Prop) :=
    { Hom := fun a b => ULift (PLift (a.down → b.down))
      id := fun _ => ULift.up (PLift.up id)
      comp := fun f g => ULift.up (PLift.up (fun x => g.down.down (f.down.down x)))
      id_comp := fun _ => rfl
      comp_id := fun _ => rfl
      assoc := fun _ _ _ => rfl }
  let instD : CategoryTheory.Category (ULift (Unit → Prop)) :=
    { Hom := fun a b => ULift (PLift (a.down () → b.down ()))
      id := fun _ => ULift.up (PLift.up id)
      comp := fun f g => ULift.up (PLift.up (fun x => g.down.down (f.down.down x)))
      id_comp := fun _ => rfl
      comp_id := fun _ => rfl
      assoc := fun _ _ _ => rfl }
  let Kf : CategoryTheory.Cat.of (ULift Prop) ⟶ CategoryTheory.Cat.of (ULift Prop) :=
    ((CategoryTheory.Functor.const (ULift Prop)).obj (ULift.up False : ULift Prop)).toCatHom
  let C : CategoryTheory.Functor (ULift Bool) CategoryTheory.Cat :=
    { obj := fun _ => CategoryTheory.Cat.of (ULift Prop)
      map := fun {i j} _ => if i.down = j.down then CategoryTheory.CategoryStruct.id _ else Kf
      map_id := by
        intro i
        exact if_pos rfl
      map_comp := by
        intro i j k f g
        have hf : i.down = true → j.down = true := PLift.down (ULift.down f)
        have hg : j.down = true → k.down = true := PLift.down (ULift.down g)
        obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j <;> obtain ⟨_ | _⟩ := k <;>
          simp at hf hg ⊢ }
  obtain ⟨e⟩ := @h (ULift Bool) instJ C (ULift (Unit → Prop)) instD
  have hCmap : ∀ {i j : ULift Bool} (f : i ⟶ j) (X : ULift Prop),
      ULift.down (α := Prop) ((C.map f).toFunctor.obj X) ↔ (i.down = j.down ∧ X.down) := by
    intro i j f X
    show ULift.down (α := Prop) ((if i.down = j.down then
      CategoryTheory.CategoryStruct.id (CategoryTheory.Cat.of (ULift Prop)) else Kf).toFunctor.obj X)
      ↔ _
    by_cases hij : i.down = j.down
    · rw [if_pos hij]
      exact ⟨fun hh => And.intro hij hh, fun hh => hh.2⟩
    · rw [if_neg hij]
      exact ⟨fun hh => False.elim hh, fun hh => absurd hh.1 hij⟩
  have mk : ∀ (X Y : CategoryTheory.Grothendieck C) (hb : X.base.down = true → Y.base.down = true),
      (ULift.down (α := Prop) ((C.map (ULift.up (PLift.up hb))).toFunctor.obj X.fiber) →
        ULift.down (α := Prop) Y.fiber) → Nonempty (X ⟶ Y) :=
    fun X Y hb hf =>
      ⟨CategoryTheory.Grothendieck.Hom.mk (X := X) (Y := Y) (ULift.up (PLift.up hb))
        (ULift.up (PLift.up hf))⟩
  have hG : ∀ X Y : CategoryTheory.Grothendieck C, Nonempty (X ⟶ Y) ∨ Nonempty (Y ⟶ X) := by
    have key : ∀ (c : Bool) (x y : C.obj ⟨c⟩),
        Nonempty ((⟨⟨c⟩, x⟩ : CategoryTheory.Grothendieck C) ⟶ ⟨⟨c⟩, y⟩) ∨
        Nonempty ((⟨⟨c⟩, y⟩ : CategoryTheory.Grothendieck C) ⟶ ⟨⟨c⟩, x⟩) := by
      intro c x y
      by_cases hx : ULift.down (α := Prop) x
      · exact Or.inr (mk _ _ id (fun _ => hx))
      · exact Or.inl (mk _ _ id (fun hh => absurd ((hCmap _ x).mp hh).2 hx))
    intro X Y
    obtain ⟨⟨b⟩, x⟩ := X
    obtain ⟨⟨b'⟩, y⟩ := Y
    cases b <;> cases b'
    · exact key false x y
    · exact Or.inl (mk _ _ (fun _ => rfl) (fun hh => absurd ((hCmap _ x).mp hh).1 Bool.false_ne_true))
    · exact Or.inr (mk _ _ (fun _ => rfl) (fun hh => absurd ((hCmap _ y).mp hh).1 Bool.false_ne_true))
    · exact key true x y
  have hDcomp : ∀ F1 F2 : CategoryTheory.Grothendieck C ⥤ ULift (Unit → Prop),
      Nonempty (F1 ⟶ F2) ∨ Nonempty (F2 ⟶ F1) := by
    intro F1 F2
    have mkNT : ∀ G1 G2 : CategoryTheory.Grothendieck C ⥤ ULift (Unit → Prop),
        (∀ X, (G1.obj X).down () → (G2.obj X).down ()) → Nonempty (G1 ⟶ G2) :=
      fun G1 G2 hle => Nonempty.intro
        (NatTrans.mk (fun X => ULift.up (PLift.up (hle X))) (fun _ _ _ => rfl))
    by_cases hle : ∀ X, (F1.obj X).down () → (F2.obj X).down ()
    · exact Or.inl (mkNT F1 F2 hle)
    · rw [not_forall] at hle
      obtain ⟨X0, hX0⟩ := hle
      rw [Classical.not_imp] at hX0
      obtain ⟨hA, hB⟩ := hX0
      refine Or.inr (mkNT F2 F1 fun Y hY => ?_)
      rcases hG X0 Y with h1 | h1
      · obtain ⟨g⟩ := h1
        exact PLift.down (ULift.down (F1.map g)) hA
      · obtain ⟨g⟩ := h1
        exact absurd (PLift.down (ULift.down (F2.map g)) hY) hB
  have bool_aux : ∀ a b : Bool, (a = true → b = true) → b = false → a = false := by decide
  let fib1 : ∀ j : ULift Bool, C.obj j ⥤ ULift (Unit → Prop) := fun j =>
    { obj := fun X => ULift.up (fun _ => j.down = true ∧ ULift.down (α := Prop) X)
      map := fun {X Y} f => ULift.up (PLift.up
        (fun (hh : j.down = true ∧ ULift.down (α := Prop) X) =>
          And.intro hh.1 (PLift.down (ULift.down f) hh.2)))
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let fib2 : ∀ j : ULift Bool, C.obj j ⥤ ULift (Unit → Prop) := fun j =>
    { obj := fun _ => ULift.up (fun _ => j.down = false)
      map := fun _ => ULift.up (PLift.up id)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let S1 : OMA.S_mo_268068.SectionFamily C (ULift (Unit → Prop)) :=
    { fib := fib1
      hom := fun {i j} f =>
        { app := fun X => ULift.up (PLift.up
            (fun (hh : j.down = true ∧ ULift.down (α := Prop) ((C.map f).toFunctor.obj X)) =>
              And.intro (((hCmap f X).mp hh.2).1.trans hh.1) ((hCmap f X).mp hh.2).2))
          naturality := fun _ _ _ => rfl }
      hom_id := fun _ => CategoryTheory.NatTrans.ext (funext fun _ => rfl)
      hom_comp := fun _ _ _ _ _ => CategoryTheory.NatTrans.ext (funext fun _ => rfl) }
  let S2 : OMA.S_mo_268068.SectionFamily C (ULift (Unit → Prop)) :=
    { fib := fib2
      hom := fun {i j} f =>
        { app := fun _ => ULift.up (PLift.up
            (fun (hh : j.down = false) => bool_aux i.down j.down (PLift.down (ULift.down f)) hh))
          naturality := fun _ _ _ => rfl }
      hom_id := fun _ => CategoryTheory.NatTrans.ext (funext fun _ => rfl)
      hom_comp := fun _ _ _ _ _ => CategoryTheory.NatTrans.ext (funext fun _ => rfl) }
  have no12 : (S1 ⟶ S2) → False := fun m =>
    absurd (PLift.down (ULift.down
      (((show OMA.S_mo_268068.SectionHom S1 S2 from m).app ⟨true⟩).app (ULift.up True)))
      (show true = true ∧ True from And.intro rfl trivial))
      (show ¬ (true = false) from by decide)
  have no21 : (S2 ⟶ S1) → False := fun m =>
    (show false = true ∧ False from PLift.down (ULift.down
      (((show OMA.S_mo_268068.SectionHom S2 S1 from m).app ⟨false⟩).app (ULift.up False)))
      (show false = false from rfl)).2
  rcases hDcomp (e.inverse.obj S1) (e.inverse.obj S2) with h1 | h1
  · obtain ⟨p⟩ := h1
    exact no12 (e.counitInv.app S1 ≫ e.functor.map p ≫ e.counit.app S2)
  · obtain ⟨p⟩ := h1
    exact no21 (e.counitInv.app S2 ≫ e.functor.map p ≫ e.counit.app S1)
