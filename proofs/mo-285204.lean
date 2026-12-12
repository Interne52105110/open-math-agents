import OMAStatements.S_mo_285204
import Mathlib

/-!
Both counits force the diagonal, so the antipode supplies inverses.
Conversely the group inverse is forced by the antipode identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_285204.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X
    refine ⟨(fun x => (x,x), fun _ => PUnit.unit), ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
    intro p hp
    exact Prod.ext (funext fun x => Prod.ext (hp.1 x) (hp.2 x)) (Subsingleton.elim _ _)
  · intro X H
    have hd (x : X) : H.Δ x = (x,x) := Prod.ext (H.counit_left x) (H.counit_right x)
    refine ⟨hd, ?_⟩
    let g : CommGroup X :=
      { mul := H.m
        one := H.e
        inv := H.S
        mul_assoc := H.mul_assoc
        mul_comm := H.mul_comm
        one_mul := H.one_mul
        mul_one := H.mul_one
        inv_mul_cancel := fun x => by
          change H.m (H.S x) x = H.e
          simpa only [hd] using H.antipode_left x }
    exact ⟨g, fun _ _ => rfl, rfl, fun _ => rfl⟩
  · intro X _
    refine ⟨⟨(· * ·), 1, fun x => (x,x), fun _ => PUnit.unit, Inv.inv,
      mul_assoc, mul_comm, one_mul, mul_one, fun _ => rfl, fun _ => rfl,
      inv_mul_cancel, mul_inv_cancel⟩, ⟨fun _ _ => rfl, rfl⟩, ?_⟩
    rintro ⟨m,e,d,t,s,ha,hc,hl,hr,hd,hd',hs,hs'⟩ ⟨hm,he⟩
    change ∀ x y, m x y = x * y at hm
    change e = 1 at he
    have em : m = (· * ·) := funext fun x => funext (hm x)
    have ed : d = fun x => (x,x) := funext fun x => Prod.ext (hd x) (hd' x)
    have et : t = fun _ => PUnit.unit := Subsingleton.elim _ _
    subst m e d t
    have es : s = Inv.inv := funext fun x => eq_inv_of_mul_eq_one_left (hs x)
    subst s
    rfl
