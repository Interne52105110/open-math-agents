import OMAStatements.S_mo_372253
import Mathlib

/-!
Transport the comparison maps across the currying isomorphism.
Postcompose each homotopy by the corresponding component or its inverse.
-/

open OMA.S_mo_372253 CategoryTheory Limits Opposite SimplicialCategory in
theorem OMA.solution : type_of% @OMA.S_mo_372253.main := by
  intro I _ C _ _ _ _ _ A curry J _ F U c hc T
  obtain ⟨e⟩ := curry T
  have transfer {P Q : Iᵒᵖ ⥤ SSet} (a : Cone P) (b : Cone Q)
      (i : P ≅ Q) (j : a.pt ≅ b.pt)
      (comm : ∀ x, a.π.app x ≫ i.hom.app x = j.hom ≫ b.π.app x)
      (ha : SpaceLimit a) : SpaceLimit b := by
    intro K
    have comp (u : K ⟶ a.pt) :
        comparison a u ≫ i.hom = comparison b (u ≫ j.hom) := by
      apply NatTrans.ext
      funext x
      simp [comparison, comm]
    have back (u : K ⟶ b.pt) :
        comparison b u ≫ i.inv = comparison a (u ≫ j.inv) := by
      apply (cancel_mono i.hom).mp
      rw [comp]
      simp
    constructor
    · intro t
      obtain ⟨u, H, h⟩ := (ha K).1 (t ≫ i.inv)
      refine ⟨u ≫ j.hom, H ≫ i.hom, ?_⟩
      intro x
      rw [← comp]
      simp only [NatTrans.comp_app, ← Category.assoc, (h x).1, (h x).2]
      simp
    · rintro u v ⟨H, h⟩
      have hh : Homotopic (comparison a (u ≫ j.inv)) (comparison a (v ≫ j.inv)) := by
        refine ⟨H ≫ i.inv, ?_⟩
        intro x
        rw [← back, ← back]
        simp only [NatTrans.comp_app, ← Category.assoc, (h x).1, (h x).2, and_self]
      obtain ⟨l, hl, hr⟩ := (ha K).2 _ _ hh
      refine ⟨l ≫ j.hom, ?_, ?_⟩
      · rw [← Category.assoc, hl]
        simp
      · rw [← Category.assoc, hr]
        simp
  exact transfer (((sHomFunctor C).flip.obj ((dual A).obj (op T))).mapCone (F.mapCocone c).op)
    (((sHomFunctor C).obj (op T)).mapCone ((F.op ⋙ dual A).mapCone c.op))
    (NatIso.ofComponents (fun x => e.app (op (F.obj (U.obj x.unop))))
      (fun f => e.hom.naturality (F.map (U.map f.unop)).op)) (e.app (op (F.obj c.pt)))
    (fun x => e.hom.naturality ((F.map (c.ι.app x.unop)).op))
    (hc ((dual A).obj (op T)))