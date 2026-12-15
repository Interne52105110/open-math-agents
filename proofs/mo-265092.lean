import OMAStatements.S_mo_265092
import Mathlib

/-!
Induction on localized arrows preserves uniqueness at a zero object.
For the single projective complex, maps modulo homotopy are cycles modulo
boundaries, and passage to the derived category preserves these maps.
-/

open CategoryTheory Category Limits Localization HomologicalComplex OMA.S_mo_265092 in
theorem OMA.solution : type_of% @OMA.S_mo_265092.main := by
  classical
  constructor
  · intro C _ _ _ W
    have ht : IsZero (⊤_ C) :=
      (isZero_zero C).of_iso HasZeroObject.zeroIsoTerminal.symm
    let S := terminalSphere C
    have hs : IsZero S := by
      apply (isZero_zero C).of_iso
      refine ⟨(isZero_zero C).from_ S, (isZero_zero C).to_ S, ?_, (isZero_zero C).eq_of_src _ _⟩
      unfold S terminalSphere
      apply coprod.hom_ext <;> apply ht.eq_of_src
    have hz : IsZero (W.Q.obj S) := by
      constructor
      · intro Y
        obtain ⟨X, rfl⟩ := (Construction.objEquiv W).surjective Y
        refine ⟨⟨⟨W.Q.map (hs.to_ X)⟩, fun f => ?_⟩⟩
        change W.Q.obj S ⟶ W.Q.obj X at f
        refine induction_structuredArrow W.Q W (X := S)
          (fun g => g.hom = W.Q.map (hs.to_ g.right)) ?_ ?_ ?_
          (StructuredArrow.mk f)
        · exact (W.Q.map_id S).symm.trans (congrArg W.Q.map (hs.eq_of_src _ _))
        · intro A B u g h
          change g = W.Q.map (hs.to_ A) at h
          change g ≫ W.Q.map u = W.Q.map (hs.to_ B)
          rw [h, ← Functor.map_comp, hs.eq_to (_ ≫ u)]
        · intro A B u hu g h
          change g = W.Q.map (hs.to_ B) at h
          change g ≫ (isoOfHom W.Q W u hu).inv = W.Q.map (hs.to_ A)
          rw [Iso.comp_inv_eq, h]
          change _ = _ ≫ W.Q.map u
          rw [← Functor.map_comp, hs.eq_to (hs.to_ A ≫ u)]
      · intro Y
        obtain ⟨X, rfl⟩ := (Construction.objEquiv W).surjective Y
        refine ⟨⟨⟨W.Q.map (hs.from_ X)⟩, fun f => ?_⟩⟩
        change W.Q.obj X ⟶ W.Q.obj S at f
        refine induction_costructuredArrow W.Q W (Y := S)
          (fun g => g.hom = W.Q.map (hs.from_ g.left)) ?_ ?_ ?_
          (CostructuredArrow.mk f)
        · exact (W.Q.map_id S).symm.trans (congrArg W.Q.map (hs.eq_of_tgt _ _))
        · intro A B u g h
          change g = W.Q.map (hs.from_ B) at h
          change W.Q.map u ≫ g = W.Q.map (hs.from_ A)
          rw [h, ← Functor.map_comp, hs.eq_from (u ≫ _)]
        · intro A B u hu g h
          change g = W.Q.map (hs.from_ A) at h
          change (isoOfHom W.Q W u hu).inv ≫ g = W.Q.map (hs.from_ B)
          rw [Iso.inv_comp_eq, h]
          change _ = W.Q.map u ≫ _
          rw [← Functor.map_comp, hs.eq_from (u ≫ hs.from_ B)]
    exact ⟨hz, fun _ q hq => hz.of_iso (isoOfHom W.Q W q hq)⟩
  · let _ := integerDerived
    intro K j
    let P := ModuleCat.of ℤ ℤ
    let S := (single IntegerModules (.up ℤ) j).obj P
    let T := HomotopyCategory.quotient IntegerModules (.up ℤ)
    have hp : Projective P := by unfold P; infer_instance
    have hkp : CochainComplex.IsKProjective S := by
      exact CochainComplex.isKProjective_of_projective S j
    let e := DerivedCategory.quotientCompQhIso IntegerModules
    let a : (DerivedCategory.Q.obj S ⟶ DerivedCategory.Q.obj K) ≃+
        (DerivedCategory.Qh.obj (T.obj S) ⟶ DerivedCategory.Qh.obj (T.obj K)) :=
      { Iso.homCongr (e.app S).symm (e.app K).symm with
        map_add' := by
          intro f g
          simp [Iso.homCongr, CategoryTheory.Preadditive.comp_add, CategoryTheory.Preadditive.add_comp] }
    let b := AddEquiv.ofBijective
      (DerivedCategory.Qh.mapAddHom (X := T.obj S) (Y := T.obj K))
      (CochainComplex.IsKProjective.Qh_map_bijective S (T.obj K))
    let c := singleObjCyclesSelfIso (.up ℤ) j P
    let d := singleObjHomologySelfIso (.up ℤ) j P
    let F : (T.obj S ⟶ T.obj K) → (P ⟶ K.homology j) :=
      fun f => d.inv ≫ homologyMap (T.preimage f) j
    have hf (f : S ⟶ K) : F (T.map f) = d.inv ≫ homologyMap f j := by
      exact congrArg (d.inv ≫ ·) ((HomotopyCategory.homotopyOfEq
        (T.preimage (T.map f)) f (T.map_preimage _)).homologyMap_eq j)
    let L : (T.obj S ⟶ T.obj K) →+ (P ⟶ K.homology j) :=
      AddMonoidHom.mk' F (by
        intro x y
        obtain ⟨f, rfl⟩ := T.map_surjective x
        obtain ⟨g, rfl⟩ := T.map_surjective y
        rw [← T.map_add, hf, hf, hf, homologyMap_add, CategoryTheory.Preadditive.comp_add])
    let z (f : S ⟶ K) := c.inv ≫ cyclesMap f j
    have hl (f : S ⟶ K) : L (T.map f) = z f ≫ K.homologyπ j := by
      change F _ = _
      rw [hf]
      unfold z c d
      rw [assoc, ← homologyπ_naturality, ← assoc, singleObjCyclesSelfIso_inv_homologyπ]
    have hi (f : S ⟶ K) : z f ≫ K.iCycles j =
        (singleObjXSelf (.up ℤ) j P).inv ≫ f.f j := by
      unfold z c
      rw [assoc, cyclesMap_i, ← assoc, singleObjCyclesSelfIso_inv_iCycles]
    have bij : Function.Bijective L := by
      constructor
      · apply (injective_iff_map_eq_zero L).2
        intro x hx
        obtain ⟨f, rfl⟩ := T.map_surjective x
        rw [hl] at hx
        obtain ⟨A, π, hπ, u, hu⟩ :=
          (K.comp_homologyπ_eq_zero_iff_up_to_refinements (j-1) j (by simp) (z f)).mp hx
        let v := Projective.factorThru (𝟙 P) π ≫ u
        have hv : z f = v ≫ K.toCycles (j-1) j := by
          unfold v
          rw [assoc, ← hu, Projective.factorThru_comp_assoc, id_comp]
        let w := (singleObjXSelf (.up ℤ) j P).hom ≫ v
        have hw : f.f j = w ≫ K.d (j-1) j := by
          rw [← cancel_epi (singleObjXSelf (.up ℤ) j P).inv, ← hi, hv, assoc, toCycles_i]
          unfold w
          rw [assoc (singleObjXSelf (.up ℤ) j P).hom, Iso.inv_hom_id_assoc]
        rw [← T.map_zero]
        apply HomotopyCategory.eq_of_homotopy
        refine ⟨fun i k => if h : i = j ∧ k = j-1 then
          eqToHom (congrArg S.X h.1) ≫ w ≫ eqToHom (congrArg K.X h.2.symm) else 0, ?_, ?_⟩
        · intro i k h
          apply dif_neg
          rintro ⟨rfl, rfl⟩
          apply h
          change _ + 1 = _
          omega
        · intro i
          by_cases h : i = j
          · subst i
            rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel j (j+1) from rfl),
              prevD_eq _ (show (ComplexShape.up ℤ).Rel (j-1) j by change j-1+1 = j; omega)]
            rw [hw]
            simp [S]
          · exact (isZero_single_obj_X (.up ℤ) j P i h).eq_of_src _ _
      · intro y
        let u := Projective.factorThru y (K.homologyπ j)
        let f : S ⟶ K := mkHomFromSingle (u ≫ K.iCycles j)
          (fun k _ => by rw [assoc, iCycles_d, comp_zero])
        refine ⟨T.map f, ?_⟩
        have he : z f = u := by
          rw [← cancel_mono (K.iCycles j), hi]
          unfold f
          rw [mkHomFromSingle_f, Iso.inv_hom_id_assoc]
        rw [hl, he]
        exact Projective.factorThru_comp _ _
    let evalOne (R : Type) [CommRing R] (M : ModuleCat.{0} R) : (R →ₗ[R] M) ≃+ M :=
      (LinearMap.ringLmapEquivSelf R R M).toAddEquiv
    let r : (P ⟶ K.homology j) ≃+ K.homology j :=
      ModuleCat.homAddEquiv.trans (evalOne ℤ (K.homology j))
    exact ⟨a.trans (b.symm.trans ((AddEquiv.ofBijective L bij).trans r))⟩
