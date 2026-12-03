import OMAStatements.S_mo_354480
import Mathlib

/-!
Transpose along the adjunction: for g : L X ⟶ L Y let k be its transpose η X ≫ R g. Then
L f = g iff f ≫ η Y = k, and the coaction condition on g is exactly that k equalises the two
maps of the fork. Since every map into R L Y is a transpose, the universal property of the fork
is the unique lifting property of the statement.
-/

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_354480.main := by
  intro C _ D _ L R a Y
  have hB : ∀ {X Y' : C} (f : X ⟶ Y'),
      a.homEquiv X (L.obj Y') (L.map f) = f ≫ a.unit.app Y' := by
    intro X Y' f
    rw [Adjunction.homEquiv_unit]
    exact a.unit_naturality f
  have hiff : ∀ (X : C) (g : L.obj X ⟶ L.obj Y) (f : X ⟶ Y),
      L.map f = g ↔ f ≫ a.unit.app Y = a.homEquiv X _ g := by
    intro X g f
    rw [← hB f]
    exact (a.homEquiv X _).apply_eq_iff_eq.symm
  have hC : ∀ (X : C) (g : L.obj X ⟶ L.obj Y),
      (g ≫ L.map (a.unit.app Y) = L.map (a.unit.app X) ≫ L.map (R.map g)) ↔
      a.homEquiv X _ g ≫ a.unit.app (R.obj (L.obj Y)) =
        a.homEquiv X _ g ≫ R.map (L.map (a.unit.app Y)) := by
    intro X g
    have e1 : a.homEquiv X _ (g ≫ L.map (a.unit.app Y)) =
        a.homEquiv X _ g ≫ R.map (L.map (a.unit.app Y)) := a.homEquiv_naturality_right g _
    have e2 : a.homEquiv X _ (L.map (a.unit.app X) ≫ L.map (R.map g)) =
        a.homEquiv X _ g ≫ a.unit.app (R.obj (L.obj Y)) := by
      rw [← L.map_comp, hB, Adjunction.homEquiv_unit]
    refine (a.homEquiv X _).apply_eq_iff_eq.symm.trans ?_
    constructor
    · intro h
      exact (e2.symm.trans h.symm).trans e1
    · intro h
      exact e1.trans (h.symm.trans e2.symm)
  constructor
  · rintro ⟨hl⟩ X g hg
    obtain ⟨f, hf, huniq⟩ := Fork.IsLimit.existsUnique hl (a.homEquiv X _ g) ((hC X g).mp hg)
    exact ⟨f, (hiff X g f).mpr hf, fun f' hf' => huniq f' ((hiff X g f').mp hf')⟩
  · intro h
    refine ⟨Fork.IsLimit.mk' _ fun s => ?_⟩
    have hk : a.homEquiv s.pt (L.obj Y) ((a.homEquiv s.pt (L.obj Y)).symm s.ι) = s.ι :=
      Equiv.apply_symm_apply _ _
    have hg := (hC s.pt ((a.homEquiv s.pt (L.obj Y)).symm s.ι)).mpr (by rw [hk]; exact s.condition)
    have hu := h s.pt _ hg
    have hm : ∀ m : s.pt ⟶ Y,
        m ≫ a.unit.app Y = s.ι ↔ L.map m = (a.homEquiv s.pt (L.obj Y)).symm s.ι := by
      intro m
      rw [hiff, hk]
    exact ⟨hu.exists.choose, (hm _).mpr hu.exists.choose_spec,
      fun {m} hm' => hu.unique ((hm m).mp hm') hu.exists.choose_spec⟩
