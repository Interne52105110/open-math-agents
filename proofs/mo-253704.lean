import OMAStatements.S_mo_253704
import Mathlib

/-!
Shift equivalences preserve endomorphisms and negative vanishing.
Use the triangle from B shifted once to P to A. Exactness makes
endomorphisms scalar, and both nonzero arrows obstruct a shifted heart object.
-/

open OMA.S_mo_253704 CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated in
theorem OMA.solution : type_of% @OMA.S_mo_253704.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k _ C _ _ _ _ S g h P
    obtain ⟨u⟩ := h
    exact ⟨fun h => h.2,fun h => ⟨⟨g,⟨u.app P⟩⟩,h⟩⟩
  · intro k _ C _ _ _ _ _ _ S g h P m
    obtain ⟨u⟩ := h
    let F := shiftFunctor C m
    let d : (P ⟶ P) ≃ₗ[k] (P⟦m⟧ ⟶ P⟦m⟧) :=
      LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective,F.map_surjective⟩
    constructor
    · rintro ⟨_,hz,⟨e⟩⟩
      refine ⟨⟨g,⟨u.app _⟩⟩,?_,⟨d.symm.trans e⟩⟩
      intro i hi f
      let v : P⟦m⟧⟦i⟧ ≅ P⟦i⟧⟦m⟧ := (shiftFunctorComm C m i).app P
      obtain ⟨a,ha⟩ := F.map_surjective (X := P) (Y := P⟦i⟧) (f ≫ v.hom)
      rw [hz i hi a,F.map_zero] at ha
      exact (cancel_mono v.hom).mp (ha.symm.trans zero_comp.symm)
    · rintro ⟨_,hz,⟨e⟩⟩
      refine ⟨⟨g,⟨u.app _⟩⟩,?_,⟨d.trans e⟩⟩
      intro i hi f
      let v : P⟦i⟧⟦m⟧ ≅ P⟦m⟧⟦i⟧ := (shiftFunctorComm C i m).app P
      apply F.map_injective
      rw [F.map_zero,← cancel_mono v.hom,zero_comp]
      exact hz i hi _
  · intro k _ C _ _ _ _ _ _ _ _ S g t h L m hl hr he
    obtain ⟨u⟩ := h
    obtain ⟨e⟩ := he
    let F := shiftFunctor C m
    let d : (L ⟶ L) ≃ₗ[k] (L⟦m⟧ ⟶ L⟦m⟧) :=
      LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective,F.map_surjective⟩
    refine ⟨⟨g,⟨u.app _⟩⟩,?_,⟨d.symm.trans e⟩⟩
    intro i hi f
    have := t.isGE_shift L 0 m (-m)
    exact t.zero_of_isLE_of_isGE f (-m) (-m-i) (by omega)
      (t.isLE_shift L 0 m (-m)) (t.isGE_shift _ (-m) i (-m-i))
  · intro k _ C _ _ _ _ _ _ _ _ S g t h A B ha ha' hb hb' ea eb h0 h1 e ne
    obtain ⟨u⟩ := h
    obtain ⟨da⟩ := ea
    obtain ⟨db⟩ := eb
    let U := B⟦(1 : ℤ)⟧
    let F := shiftFunctor C (1 : ℤ)
    let du : (U ⟶ U) ≃ₗ[k] k :=
      (LinearEquiv.ofBijective (F.mapLinearMap k (X := B) (Y := B))
        ⟨F.map_injective,F.map_surjective⟩).symm.trans db
    have hu : t.IsLE U (-1) := t.isLE_shift B 0 1 (-1)
    have hu' : t.IsGE U (-1) := t.isGE_shift B 0 1 (-1)
    have h2 (f : U⟦(1 : ℤ)⟧ ⟶ A) : f = 0 :=
      t.zero_of_isLE_of_isGE f (-2) 0 (by decide) (t.isLE_shift U (-1) 1 (-2)) ha'
    have scalar {X : C} (d : (X ⟶ X) ≃ₗ[k] k) (f : X ⟶ X) : ∃ c : k, f = c • 𝟙 X := by
      by_cases hn : d (𝟙 X) = 0
      · have hid : 𝟙 X = 0 := d.injective (hn.trans (map_zero d).symm)
        exact ⟨0,by rw [zero_smul,← Category.id_comp f,hid,zero_comp]⟩
      · refine ⟨d f / d (𝟙 X),d.injective ?_⟩
        rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]
    obtain ⟨P,i,q,ht⟩ := distinguished_cocone_triangle₂ e
    let T := Triangle.mk i q e
    have hT : T ∈ distTriang C := ht
    have ei : e ≫ F.map i = 0 := comp_distTriang_mor_zero₃₁ T hT
    have nq : q ≠ 0 := by
      intro hq
      obtain ⟨f,hf⟩ := T.yoneda_exact₃ hT (𝟙 A) (by change q ≫ 𝟙 A = 0; simp [hq])
      change 𝟙 A = e ≫ f at hf
      rw [h2 f,comp_zero] at hf
      exact ne (by rw [← Category.id_comp e,hf,zero_comp])
    have ni : i ≠ 0 := by
      intro hi
      obtain ⟨f,hf⟩ := T.coyoneda_exact₁ hT (𝟙 (F.obj U)) (by
        change 𝟙 _ ≫ F.map i = 0
        rw [hi,F.map_zero,comp_zero])
      change 𝟙 _ = f ≫ e at hf
      rw [h2 f] at hf
      replace hf : 𝟙 (F.obj U) = 0 := hf.trans zero_comp
      change 𝟙 (B⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧) = 0 at hf
      exact ne (by rw [← Category.comp_id e,hf,comp_zero])
    have factor {X : C} (f : P ⟶ X) (hf : i ≫ f = 0) : ∃ a : A ⟶ X, f = q ≫ a :=
      T.yoneda_exact₂ hT f hf
    have van {X : C} (hx : ∀ a : A ⟶ X, a = 0) (hy : ∀ b : U ⟶ X, b = 0)
        (f : P ⟶ X) : f = 0 := by
      obtain ⟨a,rfl⟩ := factor f (hy _)
      rw [hx a,comp_zero]
    have pu (f : P ⟶ U) : f = 0 := by
      obtain ⟨c,hc⟩ := scalar du (i ≫ f)
      have hh : e ≫ F.map (i ≫ f) = 0 := by rw [F.map_comp,← Category.assoc,ei,zero_comp]
      rw [hc,F.map_smul,F.map_id,Linear.comp_smul,Category.comp_id] at hh
      have hz := (smul_eq_zero.mp hh).resolve_right ne
      rw [hz,zero_smul] at hc
      obtain ⟨a,rfl⟩ := factor f hc
      rw [h1 a,comp_zero]
    refine ⟨P,⟨⟨g,⟨u.app P⟩⟩,?_,?_⟩,?_⟩
    · intro n hn f
      have hg := t.isGE_shift A 0 n (-n)
      have hg' := t.isGE_shift U (-1) n (-1-n)
      have vA (a : P ⟶ A⟦n⟧) : a = 0 :=
        van (fun x => t.zero_of_isLE_of_isGE x 0 (-n) (by omega) ha hg)
          (fun x => t.zero_of_isLE_of_isGE x (-1) (-n) (by omega) hu hg) a
      have vB (a : P ⟶ U⟦n⟧) : a = 0 := by
        refine van ?_ (fun x => t.zero_of_isLE_of_isGE x (-1) (-1-n) (by omega) hu hg') a
        intro x
        by_cases he : n = -1
        · subst n
          let v : U⟦(-1 : ℤ)⟧ ≅ B := (shiftEquiv C (1 : ℤ)).unitIso.symm.app B
          rw [← cancel_mono v.hom,zero_comp]
          exact h0 _
        · exact t.zero_of_isLE_of_isGE x 0 (-1-n) (by omega) ha hg'
      obtain ⟨b,hb₁⟩ := (T⟦n⟧).coyoneda_exact₂ (T.shift_distinguished hT n) f (vA _)
      rw [hb₁]
      exact (congrArg (fun z : P ⟶ U⟦n⟧ => z ≫ (T⟦n⟧).mor₁) (vB b)).trans zero_comp
    · let l : k →ₗ[k] (P ⟶ P) := (LinearMap.id : k →ₗ[k] k).smulRight (𝟙 P)
      refine ⟨(LinearEquiv.ofBijective l ⟨?_,?_⟩).symm⟩
      · intro x y he
        have hq : 𝟙 P ≠ 0 := fun h => nq (by rw [← Category.id_comp q,h,zero_comp])
        exact sub_eq_zero.mp ((smul_eq_zero.mp (show (x-y) • 𝟙 P = 0 by
          rw [sub_smul]; exact sub_eq_zero.mpr he)).resolve_right hq)
      · intro f
        obtain ⟨a,ha₁⟩ := factor (f ≫ q)
          (t.zero_of_isLE_of_isGE _ (-1) 0 (by decide) hu ha')
        obtain ⟨c,hc⟩ := scalar da a
        refine ⟨c,Eq.symm (sub_eq_zero.mp ?_)⟩
        change f - c • 𝟙 P = 0
        obtain ⟨b,hb₁⟩ := T.coyoneda_exact₂ hT (f - c • 𝟙 P) (by
          change (f - c • 𝟙 P) ≫ q = 0
          rw [Preadditive.sub_comp,ha₁,hc]
          simp)
        rw [hb₁]
        exact (congrArg (fun z : P ⟶ U => z ≫ i) (pu b)).trans zero_comp
    · intro L m hl hr
      constructor
      intro v
      by_cases hm : m ≤ 0
      · apply ni
        rw [← cancel_mono v.hom,zero_comp]
        exact t.zero_of_isLE_of_isGE _ (-1) (-m) (by omega) hu (t.isGE_shift L 0 m (-m))
      · apply nq
        rw [← cancel_epi v.inv,comp_zero]
        exact t.zero_of_isLE_of_isGE _ (-m) 0 (by omega) (t.isLE_shift L 0 m (-m)) ha'
