import OMAStatements.S_mo_444152
import Mathlib

/-!
A cone whose apex is initial is initial: the morphism to any other cone is the unique
morphism out of the apex, and the leg conditions hold by uniqueness. The cone with apex an
initial object `Z` and legs the unique maps is therefore initial; any initial cone is
isomorphic to it, so its apex is isomorphic to `Z` and hence initial. Cocones are dual.
-/

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_444152.main := by
  intro J _ C _ F
  constructor
  · intro Z hZ
    have key : ∀ c : Cone F, IsInitial c.pt → IsInitial c := fun c h =>
      IsInitial.ofUniqueHom
        (fun d => (⟨h.to d.pt, fun _ => h.hom_ext _ _⟩ : ConeMorphism c d))
        (fun _ _ => ConeMorphism.ext _ _ (h.hom_ext _ _))
    let c₀ : Cone F :=
      { pt := Z
        π := { app := fun j => hZ.to (F.obj j), naturality := fun _ _ _ => hZ.hom_ext _ _ } }
    have h₀ : IsInitial c₀ := key c₀ hZ
    exact ⟨⟨c₀, rfl, ⟨h₀⟩⟩, fun c =>
      ⟨fun ⟨hc⟩ => ⟨IsInitial.ofIso hZ ((Cone.forget F).mapIso (h₀.uniqueUpToIso hc))⟩,
        fun ⟨h⟩ => ⟨key c h⟩⟩⟩
  · intro Z hZ
    have key : ∀ c : Cocone F, IsTerminal c.pt → IsTerminal c := fun c h =>
      IsTerminal.ofUniqueHom
        (fun d => (⟨h.from d.pt, fun _ => h.hom_ext _ _⟩ : CoconeMorphism d c))
        (fun _ _ => CoconeMorphism.ext _ _ (h.hom_ext _ _))
    let c₀ : Cocone F :=
      { pt := Z
        ι := { app := fun j => hZ.from (F.obj j), naturality := fun _ _ _ => hZ.hom_ext _ _ } }
    have h₀ : IsTerminal c₀ := key c₀ hZ
    exact ⟨⟨c₀, rfl, ⟨h₀⟩⟩, fun c =>
      ⟨fun ⟨hc⟩ => ⟨IsTerminal.ofIso hZ ((Cocone.forget F).mapIso (h₀.uniqueUpToIso hc))⟩,
        fun ⟨h⟩ => ⟨key c h⟩⟩⟩
