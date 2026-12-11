import OMAStatements.S_mo_218026
import Mathlib

/-!
The statement is false as formalised, because the lifts are required to commute strictly
(equality of functors).  Give every type the indiscrete category structure (exactly one
morphism between any two objects).  Take D and B the one-point category and E the indiscrete
category on two objects, with q picking one object.  Every functor from an indiscrete category
to the one-point category satisfies GCF (take s = e), so p and q ⋙ p do.  But q does not:
the constant functor at the object missed by q has a morphism to q and admits no strict lift.
-/

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218026.main) := by
  intro h
  let ind0 : ∀ A : Type _, SmallCategory A × Unit := fun A => (
    { Hom := fun _ _ => PUnit
      id := fun _ => PUnit.unit
      comp := fun _ _ => PUnit.unit
      id_comp := fun _ => rfl
      comp_id := fun _ => rfl
      assoc := fun _ _ _ => rfl }, ())
  have hG : ∀ (A : Type _) (p : @Functor A (ind0 A).1 PUnit (ind0 PUnit).1),
      @OMA.S_mo_218026.GCF A PUnit (ind0 A).1 (ind0 PUnit).1 p := by
    intro A p X _ e b α
    let _ : SmallCategory A := (ind0 A).1
    let _ : SmallCategory PUnit := (ind0 PUnit).1
    have hN : ∀ (F G : X ⥤ PUnit) (a c : F ⟶ G), a = c :=
      fun F G a c => NatTrans.ext (funext fun _ => rfl)
    have hA : ∀ (F G : X ⥤ A) (a c : F ⟶ G), a = c :=
      fun F G a c => NatTrans.ext (funext fun _ => rfl)
    have hh : e ⋙ p = b := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => rfl)
    refine ⟨e, hh, 𝟙 e, hN _ _ _ _, ?_⟩
    intro t k ψ _
    exact ⟨⟨⟨fun _ => PUnit.unit, fun _ _ _ => rfl⟩, ⟨fun _ => PUnit.unit, fun _ _ _ => rfl⟩,
      hA _ _ _ _, hA _ _ _ _⟩, hA _ _ _ _, hN _ _ _ _⟩
  let _ : SmallCategory PUnit := (ind0 PUnit).1
  let _ : SmallCategory (Option PUnit) := (ind0 (Option PUnit)).1
  let q : PUnit ⥤ Option PUnit :=
    { obj := fun _ => some PUnit.unit
      map := fun _ => PUnit.unit
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let p : Option PUnit ⥤ PUnit :=
    { obj := fun _ => PUnit.unit
      map := fun _ => PUnit.unit
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let b : PUnit ⥤ Option PUnit :=
    { obj := fun _ => none
      map := fun _ => PUnit.unit
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let α : b ⟶ 𝟭 PUnit ⋙ q :=
    { app := fun _ => PUnit.unit
      naturality := fun _ _ _ => rfl }
  have hq := h PUnit (Option PUnit) PUnit q p (hG _ p) (hG _ (q ⋙ p))
  obtain ⟨s, hs, -⟩ := hq PUnit (𝟭 PUnit) b α
  have hobj : (s ⋙ q).obj PUnit.unit = b.obj PUnit.unit := congrArg (fun F => F.obj PUnit.unit) hs
  exact Option.some_ne_none PUnit.unit hobj
