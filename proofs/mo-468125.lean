import OMAStatements.S_mo_468125
import Mathlib

/-!
(→) Mathlib's instance `faithful_whiskeringRight_obj`.
(←) Apply the hypothesis to a one-object category on `PUnit` and compare whiskerings of
constant natural transformations; evaluating at the unique object gives `f = g`.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_468125.main := by
  intro C D _ _ F
  constructor
  · intro hF X _
    infer_instance
  · intro h
    refine (fun (inst : Category PUnit)
      (hT : ((Functor.whiskeringRight PUnit C D).obj F).Faithful) => ?_) _
      (@h PUnit
        { Hom := fun _ _ => PUnit
          id := fun _ => PUnit.unit
          comp := fun _ _ => PUnit.unit })
    refine ⟨fun {a b} f g hfg => ?_⟩
    have key := hT.map_injective (a₁ := (Functor.const PUnit).map f)
      (a₂ := (Functor.const PUnit).map g) (by ext; simpa using hfg)
    simpa using congr_app key PUnit.unit
