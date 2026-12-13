import OMAStatements.S_mo_482832
import Mathlib

/-!
A morphism preserves the normalized coordinate. Each object maps uniquely
to the representative with group coordinate one, giving the unit isomorphism.
-/

open OMA.S_mo_482832 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_482832.main := by
  intro G X _ _
  have sub (p q : HomotopyFiber G X) : Subsingleton (p ⟶ q) := by
    constructor
    intro a b
    exact Subtype.ext (mul_right_cancel (a.2.2.trans b.2.2.symm))
  let F : HomotopyFiber G X ⥤ Discrete X :=
    { obj := fun p => Discrete.mk (p.g⁻¹ • p.x)
      map := fun {p q} a => Discrete.eqToHom' (by
        obtain ⟨g, hx, hg⟩ := a
        rw [← hx, ← hg, mul_inv_rev, mul_smul, inv_smul_smul])
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  let H := Discrete.functor (fun x : X => (⟨x, 1⟩ : HomotopyFiber G X))
  let unit : 𝟭 (HomotopyFiber G X) ≅ F ⋙ H := by
    refine NatIso.ofComponents ?_ (fun {_ _} _ => (sub _ _).elim _ _)
    intro p
    exact asIso (show p ⟶ H.obj (F.obj p) from ⟨p.g⁻¹, rfl, inv_mul_cancel _⟩)
  let counit : H ⋙ F ≅ 𝟭 (Discrete X) := by
    refine NatIso.ofComponents ?_ (fun {_ _} _ => Subsingleton.elim _ _)
    intro x
    exact eqToIso (show Discrete.mk ((1 : G)⁻¹ • x.as) = x by simp)
  exact ⟨CategoryTheory.Equivalence.mk F H unit counit, fun _ => rfl, fun _ => rfl⟩
