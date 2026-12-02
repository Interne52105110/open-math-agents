import OMAStatements.S_mo_348763
import Mathlib

/-!
Take `A = B = Bool` with the category of its order (one non-identity arrow `false ⟶ true`) and the
presheaf `Z` on `A × B` with value `Bool` at every object, an arrow between two different objects acting
as the constant `true`. The two points `true`, `false` of `Z (true, true)` have the same restriction along
`(false ⟶ true, 𝟙)` and along `(𝟙, false ⟶ true)`. For an embedding `e` into an external product, the first
equality forces the `Y`-components of `e true` and `e false` to agree, the second one the `X`-components,
so `e` is not injective at `(true, true)`.
-/

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_348763.main := by
  have key : ∀ u1 u2 v1 v2 w1 w2 x : Bool, v1 ≤ u1 → v2 ≤ u2 → w1 ≤ v1 → w2 ≤ v2 →
      (if u1 = w1 ∧ u2 = w2 then x else true) =
        (if v1 = w1 ∧ v2 = w2 then (if u1 = v1 ∧ u2 = v2 then x else true) else true) := by
    decide
  refine ⟨Bool, Bool, inferInstance, inferInstance,
    { obj := fun _ => Bool
      map := fun {U V} _ => TypeCat.ofHom
        (fun x => if U.unop.1 = V.unop.1 ∧ U.unop.2 = V.unop.2 then x else true)
      map_id := ?_
      map_comp := ?_ }, ?_⟩
  · intro U
    ext x
    simp
  · intro U V W f g
    ext x
    exact key _ _ _ _ _ _ x (leOfHom f.unop.1) (leOfHom f.unop.2) (leOfHom g.unop.1)
      (leOfHom g.unop.2)
  · rintro X Y ⟨e, hinj, hnat⟩
    have hft : (false : Bool) ≤ true := by decide
    have h1 := hnat (homOfLE hft) (𝟙 true) true
    have h2 := hnat (homOfLE hft) (𝟙 true) false
    have h3 := hnat (𝟙 true) (homOfLE hft) true
    have h4 := hnat (𝟙 true) (homOfLE hft) false
    have hy : (e true true true).2 = (e true true false).2 := by
      have h := congrArg Prod.snd (h1.symm.trans h2)
      simpa using h
    have hx : (e true true true).1 = (e true true false).1 := by
      have h := congrArg Prod.fst (h3.symm.trans h4)
      simpa using h
    have hb : (true : Bool) = false := hinj true true (Prod.ext hx hy)
    exact Bool.noConfusion hb
