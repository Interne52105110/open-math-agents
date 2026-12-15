import OMAStatements.S_mo_303549
import Mathlib

/-!
Use a point with empty source subset and full target subset.
The proposed page vanishes at the origin, whereas the abutment
there is the scalar module.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace OMA.S_mo_303549 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303549.main) := by
  intro h
  have bad (X : TopCat) (x : X) [Subsingleton X] : False := by
    obtain ⟨E, page, conv⟩ := h X X ∅ Set.univ isClosed_empty isClosed_univ (𝟙 X)
      (fun _ _ => Set.mem_univ _)
    let C := (fun {D : Type _} [Category D] (_ : X.Sheaf D) => D) (constantComplex X)
    let J := Opens.grothendieckTopology X
    let G := Sheaf.Γ J C
    let _ : G.Additive := Functor.additive_of_preserves_binary_products _
    have hzero (F : X.Sheaf C) : IsZero (relativeCohomology Set.univ F 0) := by
      let i : TopCat.of (Set.univ : Set X) ⟶ X :=
        TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      let j : X ⟶ TopCat.of (Set.univ : Set X) :=
        TopCat.ofHom ⟨fun y => ⟨y, Set.mem_univ y⟩, continuous_id.subtype_mk _⟩
      let A := TopCat.Sheaf.pullbackPushforwardAdjunction C i
      let Y := (TopCat.Sheaf.pushforward C j).obj F
      have aux {D B : Type _} [Category D] [Category B] [HasZeroMorphisms D]
          {L : D ⥤ B} {U : B ⥤ D} (a : L ⊣ U) (Z : B)
          [HasKernel (a.unit.app (U.obj Z))] :
          IsZero (kernel (a.unit.app (U.obj Z))) := by
        have hm : Mono (a.unit.app (U.obj Z)) := by
          constructor
          intro W g k eq
          have e := congrArg (fun t => t ≫ U.map (a.counit.app Z)) eq
          simp only [Category.assoc, a.right_triangle_components] at e
          exact (Category.comp_id g).symm.trans (e.trans (Category.comp_id k))
        exact isZero_kernel_of_mono _
      have hk : IsZero (relativeCoefficients Set.univ F) := aux A Y
      exact (G.map_isZero hk).of_iso (G.rightDerivedZeroIsoSelf.app _)
    have hz : IsZero ((E.page 2 (le_refl _)).X (0, 0)) := (hzero _).of_iso (page 0 0).some
    obtain ⟨F, _, htop, hbot, hg⟩ := conv 0
    have hq := hz.of_iso (hg 0 0 rfl).some.symm
    have hsub := ModuleCat.isZero_iff_subsingleton.mp hq
    have hh : IsZero (relativeCohomology (∅ : Set X) (constantComplex X) 0) := by
      apply ModuleCat.isZero_iff_subsingleton.mpr
      suffices ∀ y : relativeCohomology (∅ : Set X) (constantComplex X) 0, y = 0 from
        ⟨fun a b => (this a).trans (this b).symm⟩
      intro y
      let t : F 0 := ⟨y, by rw [htop]; trivial⟩
      let S := (F (0 + 1)).comap (F 0).subtype
      have ht : (Submodule.Quotient.mk t : (F 0) ⧸ S) = 0 := hsub.elim _ _
      have ht' : y ∈ F (0 + 1) := (Submodule.Quotient.mk_eq_zero S).mp ht
      rwa [hbot, Submodule.mem_bot] at ht'
    have hrel : Nonempty (relativeCoefficients (∅ : Set X) (constantComplex X) ≅
        constantComplex X) := by
      let i : TopCat.of (∅ : Set X) ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      let A := TopCat.Sheaf.pullbackPushforwardAdjunction C i
      have hz' : IsZero ((TopCat.Sheaf.pullback C i).obj (constantComplex X)) := by
        apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr
        intro y
        exact y.property.elim
      let R := TopCat.Sheaf.pushforward C i
      let _ : R.Additive := Functor.additive_of_preserves_binary_products _
      have eq : A.unit.app (constantComplex X) = 0 := (R.map_isZero hz').eq_of_tgt _ _
      change Nonempty (kernel (A.unit.app (constantComplex X)) ≅ constantComplex X)
      rw [eq]
      exact ⟨kernelZeroIsoSource⟩
    have hg0 : IsZero (G.obj (constantComplex X)) := hh.of_iso
      ((G.rightDerivedZeroIsoSelf.app _ ≪≫ G.mapIso hrel.some).symm)
    have localJ : J.IsLocalSite := by
      refine { eq_top_of_mem := ?_ }
      intro S hS
      have hx : x ∈ (⊤_ (Opens X)) :=
        (terminal.from (⊤ : Opens X)).le (show x ∈ (⊤ : Opens X) from trivial)
      obtain ⟨U, f, hf, hu⟩ := hS x hx
      apply top_unique
      intro V g _
      have l : V ≤ U := fun y _ => (Subsingleton.elim x y) ▸ hu
      rw [show g = homOfLE l ≫ f from Subsingleton.elim _ _]
      exact S.downward_closed hf _
    let M : C := ModuleCat.of ComplexScalars ComplexScalars
    have full : (constantSheaf J C).Full := by infer_instance
    have faithful : (constantSheaf J C).Faithful := by infer_instance
    have hu := (constantSheafΓAdj J C).unit_isIso_of_L_fully_faithful
    have hm : IsZero M := hg0.of_iso ((asIso (constantSheafΓAdj J C).unit).app M)
    exact zero_ne_one ((ModuleCat.isZero_iff_subsingleton.mp hm).elim (0 : ComplexScalars) 1)
  exact bad (TopCat.of PUnit) PUnit.unit
