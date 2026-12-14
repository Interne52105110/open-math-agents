import OMAStatements.S_mo_289903
import Mathlib

/-!
Factor every arrow through an identity and transport the resulting model structure.
At degree zero an invertible latching map would give a morphism from truth to falsity.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra in
open OMA.S_mo_289903 in
theorem OMA.solution : type_of% @OMA.S_mo_289903.main := by
  let _ : CategoryWithCofibrations Prop := cof
  let _ : CategoryWithFibrations Prop := fib
  let _ : CategoryWithWeakEquivalences Prop := weq
  have retr : (⊤ : MorphismProperty Prop).IsStableUnderRetracts := ⟨fun _ _ => trivial⟩
  let model : ModelCategory Prop := {
    categoryWithCofibrations := cof
    categoryWithFibrations := fib
    categoryWithWeakEquivalences := weq
    cm2 := by change (⊤ : MorphismProperty Prop).HasTwoOutOfThreeProperty; infer_instance
    cm3a := by exact retr
    cm3b := by exact retr
    cm3c := by change (MorphismProperty.isomorphisms Prop).IsStableUnderRetracts; infer_instance
    cm4a := by
      intro A B X Y i p hi _ _
      have : IsIso i := hi.mem
      infer_instance
    cm4b := by
      intro A B X Y i p hi _ _
      have : IsIso i := hi.mem
      infer_instance
    cm5a := by
      constructor
      intro X Y f
      exact ⟨⟨X, 𝟙 X, f, Category.id_comp _, ⟨inferInstanceAs (IsIso (𝟙 X)), trivial⟩, trivial⟩⟩
    cm5b := by
      constructor
      intro X Y f
      exact ⟨⟨X, 𝟙 X, f, Category.id_comp _, inferInstanceAs (IsIso (𝟙 X)), ⟨trivial,trivial⟩⟩⟩ }
  let O : ThinOperad := {
    operations := fun n => n = 1
    unit := rfl
    substitute := by
      intro n k hn hk
      subst n
      simp [hk] }
  have h : IsIdentityOperad O := fun _ => Iff.rfl
  let _ : CategoryWithCofibrations (OMA.S_mo_289903.Algebra O) := algebraCof h
  let _ : CategoryWithFibrations (OMA.S_mo_289903.Algebra O) := algebraFib h
  let _ : CategoryWithWeakEquivalences (OMA.S_mo_289903.Algebra O) := algebraWeq h
  let alg := ModelCategory.transport (algebraEquivalence h) rfl rfl rfl
  refine ⟨model, O, h, alg, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  let _ := algebraColimits h
  intro hc
  have empty (j : LatchingIndex 0) : False := Nat.not_lt_zero _ j.prop.2
  let F := latchingForget 0 ⋙ bar h True
  let s : Cocone F := {
    pt := (algebraEquivalence h).inverse.obj False
    ι := { app := fun j => (empty j).elim
           naturality := fun j _ _ => (empty j).elim } }
  let f := (algebraEquivalence h).functor.map (latchingMap (bar h True) 0)
  have hf : IsIso f := hc 0
  obtain ⟨u,_⟩ := hf.out
  have g : True ⟶ False :=
    u ≫ (algebraEquivalence h).functor.map (colimit.desc F s)
  exact (leOfHom g) True.intro
