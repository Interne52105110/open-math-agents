import OMAStatements.S_mo_190603
import Mathlib

/-!
The map sends g to the family p ↦ act p (g restricted). Injectivity: locally P has a point, so the
torsor property identifies the restrictions of g and g', and the sheaf property of G glues them.
Surjectivity: locally an equivariant permutation is translation by a unique element; these elements
are compatible, glue to a global g, and separation of P identifies the two families.
-/

open CategoryTheory in
open Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_190603.main := by
  intro C _ J G P act hcomm hone hmul hnat htors hloc hGsheaf hPsep
  have G1 : ∀ {X Y Z : C} (f : Z ⟶ Y) (r : Y ⟶ X) (g : G.obj (op X)),
      G.map (f ≫ r).op g = G.map f.op (G.map r.op g) := by
    intro X Y Z f r g
    rw [op_comp, Functor.map_comp]
    rfl
  have G2 : ∀ {X Y : C} (r : Y ⟶ X) (g h : G.obj (op X)),
      G.map r.op (g * h) = G.map r.op g * G.map r.op h := fun r g h => map_mul _ g h
  have T1 : ∀ Y (p : P.obj (op Y)) g g', act Y p g = act Y p g' → g = g' :=
    fun Y p g g' h => (htors Y p (act Y p g')).unique h rfl
  have T2 : ∀ Y (p q : P.obj (op Y)), ∃ g, act Y p g = q := fun Y p q => (htors Y p q).exists
  obtain ⟨toE, htoE⟩ : ∃ toE : ∀ X, G.obj (op X) → OMA.S_mo_190603.EquivariantPerm P G X act,
      ∀ X g Y f p, (toE X g).val Y f p = act Y p (G.map f.op g) :=
    ⟨fun X g => ⟨fun Y f =>
      { toFun := fun p => act Y p (G.map f.op g)
        invFun := fun p => act Y p (G.map f.op g)⁻¹
        left_inv := fun p => by
          show act Y (act Y p (G.map f.op g)) (G.map f.op g)⁻¹ = p
          rw [hmul, mul_inv_cancel, hone]
        right_inv := fun p => by
          show act Y (act Y p (G.map f.op g)⁻¹) (G.map f.op g) = p
          rw [hmul, inv_mul_cancel, hone] },
      fun Y Z f r p => by
        show P.map r.op (act Y p (G.map f.op g)) = act Z (P.map r.op p) (G.map (r ≫ f).op g)
        rw [hnat, G1],
      fun Y f p g' => by
        show act Y (act Y p g') (G.map f.op g) = act Y (act Y p (G.map f.op g)) g'
        rw [hmul, hmul, hcomm]⟩,
     fun _ _ _ _ _ => rfl⟩
  have inj : ∀ X, Function.Injective (toE X) := by
    intro X g g' h
    have hv : ∀ Y (f : Y ⟶ X) p, act Y p (G.map f.op g) = act Y p (G.map f.op g') :=
      fun Y f p => by rw [← htoE, ← htoE, h]
    obtain ⟨S, hS, hne⟩ := hloc X
    have hr' : ∀ Z (r : Z ⟶ X), S r → G.map r.op g = G.map r.op g' := fun Z r hr => by
      obtain ⟨p⟩ := hne Z r hr
      exact T1 Z p _ _ (hv Z r p)
    obtain ⟨g0, -, huniq⟩ := hGsheaf X S hS (fun Z r _ => G.map r.op g)
      (fun Z W r t _ _ => (G1 t r g).symm)
    exact (huniq g (fun _ _ _ => rfl)).trans (huniq g' (fun Z r hr => (hr' Z r hr).symm)).symm
  have surj : ∀ X, Function.Surjective (toE X) := by
    rintro X ⟨F, hnatF, heqF⟩
    obtain ⟨S, hS, hne⟩ := hloc X
    have hA : ∀ Z (r : Z ⟶ X), S r → ∃ a : G.obj (op Z), ∀ p : P.obj (op Z),
        F Z r p = act Z p a := by
      intro Z r hr
      obtain ⟨p0⟩ := hne Z r hr
      obtain ⟨a, ha⟩ := T2 Z p0 (F Z r p0)
      refine ⟨a, fun p => ?_⟩
      obtain ⟨h, rfl⟩ := T2 Z p0 p
      rw [heqF, ← ha, hmul, hmul, hcomm]
    choose a ha using hA
    have compat : ∀ (Z W : C) (r : Z ⟶ X) (t : W ⟶ Z) (hr : S r) (ht : S (t ≫ r)),
        G.map t.op (a Z r hr) = a W (t ≫ r) ht := by
      intro Z W r t hr ht
      obtain ⟨p0⟩ := hne Z r hr
      apply T1 W (P.map t.op p0)
      rw [← hnat, ← ha Z r hr, hnatF, ha W (t ≫ r) ht]
    obtain ⟨g, hg, -⟩ := hGsheaf X S hS a compat
    refine ⟨g, ?_⟩
    apply Subtype.ext
    funext Y f
    apply Equiv.ext
    intro p
    rw [htoE]
    apply hPsep Y (S.pullback f) (J.pullback_stable f hS)
    intro W t ht
    rw [hnat, ← G1, hg W (t ≫ f) ht, ← ha W (t ≫ f) ht, hnatF]
  refine ⟨fun X => Equiv.ofBijective (toE X) ⟨inj X, surj X⟩, ?_⟩
  intro X Y r Z f g h p
  refine ⟨htoE _ _ _ _ _, ?_, ?_⟩
  · show (toE X g).val Z (f ≫ r) p = (toE Y (G.map r.op g)).val Z f p
    rw [htoE, htoE, G1]
  · show (toE X (g * h)).val Z (f ≫ r) p = (toE X g).val Z (f ≫ r) ((toE X h).val Z (f ≫ r) p)
    rw [htoE, htoE, htoE, G2, hmul, hcomm]
