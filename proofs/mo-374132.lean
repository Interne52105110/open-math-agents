import OMAStatements.S_mo_374132
import Mathlib

/-!
Assemble the family pointwise and take products. Equality in the first
coordinate already detects equality in the domain.
-/

theorem OMA.solution : type_of% @OMA.S_mo_374132.main := by
  intro K R M N _ _ _ _ _ _ _ _ _ _ _ φ ψ h
  constructor
  · exact ⟨φ.prod ψ, fun _ _ e => h (congrArg Prod.fst e), fun _ => rfl⟩
  · intro ι F _ _ _ ψs
    let g : R →⋆ₐ[K] (∀ i, F i) :=
      { toFun := fun r i => ψs i r
        map_zero' := funext fun i => map_zero (ψs i)
        map_one' := funext fun i => map_one (ψs i)
        map_add' := fun x y => funext fun i => map_add (ψs i) x y
        map_mul' := fun x y => funext fun i => map_mul (ψs i) x y
        commutes' := fun k => funext fun i => (ψs i).commutes k
        map_star' := fun x => funext fun i => map_star (ψs i) x }
    exact ⟨φ.prod g, fun _ _ e => h (congrArg Prod.fst e), fun _ => rfl⟩
