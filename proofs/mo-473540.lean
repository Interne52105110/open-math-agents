import OMAStatements.S_mo_473540
import Mathlib

/-!
The base has one object and only identity maps, and the set of isomorphism classes is a
singleton, so the constant presheaf of classes is isomorphic to the representable presheaf
(all values are singletons). The level structure has singleton values while the representable
functor of the unique object E has value Hom(E,E) = ZMod 2 with two elements, so they are
not isomorphic.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_473540.main := by
  refine ⟨⟨Discrete.mk (), ⟨NatIso.ofComponents (fun X => Equiv.toIso
      { toFun := fun _ => (Discrete.eqToHom rfl : X.unop ⟶ Discrete.mk ())
        invFun := fun _ => (Quot.mk _ (Quiver.SingleObj.star _) : OMA.S_mo_473540.Classes)
        left_inv := fun q => Quot.ind
          (β := fun q : OMA.S_mo_473540.Classes =>
            (Quot.mk _ (Quiver.SingleObj.star _) : OMA.S_mo_473540.Classes) = q)
          (fun _ => rfl) q
        right_inv := fun _ => Subsingleton.elim (α := (X.unop ⟶ Discrete.mk ())) _ _ }) ?_⟩⟩, ?_⟩
  · intro X Y f
    ext x
    exact Subsingleton.elim (α := (Y.unop ⟶ Discrete.mk ())) _ _
  · rintro ⟨E, ⟨e⟩⟩
    have eq := (e.app (Opposite.op E)).toEquiv
    have hab : eq.symm (𝟙 E) = eq.symm (Multiplicative.ofAdd (1 : ZMod 2)) :=
      Subsingleton.elim (α := Unit) _ _
    have h2 := eq.symm.injective hab
    have h3 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) := h2
    exact absurd h3 (by decide)
