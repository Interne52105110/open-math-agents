import OMAStatements.S_mo_477612
import Mathlib

/-!
Restrict the composite adjunction. Naturality at the counit supplies the
second inverse needed for the comparison. The empty type inclusion gives
the negative example. For the diagonal use joint monicity of each pair.
-/

open CategoryTheory OMA.S_mo_477612 in
theorem OMA.solution : type_of% @OMA.S_mo_477612.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X A Y B _ _ _ _ i j Q _ _ a L R b G e
    exact ⟨(a.comp b).restrictFullyFaithful
      (.ofFullyFaithful (𝟭 B)) (.ofFullyFaithful i)
      ((Functor.leftUnitor _).trans e) (Functor.rightUnitor _).symm⟩
  · intro X A Y B _ _ _ _ i P _ _ a j Q _ _ b L R G e θ h F hF
    let M := R.obj (i.obj F)
    let N := j.obj (Q.obj M)
    let u : N ⟶ M := b.counit.app M
    have hc : IsIso (a.counit.app (L.obj M)) :=
      a.isIso_counit_app_iff_mem_essImage.mpr hF
    have hn : IsIso (a.counit.app (L.obj N)) :=
      a.isIso_counit_app_of_iso (e.app (Q.obj M))
    have ht : IsIso (i.map (θ.app N)) := IsIso.of_isIso_fac_right (h N)
    have hu : IsIso (Q.map u) := by unfold u; infer_instance
    have hv : IsIso (i.map ((L ⋙ P).map u) ≫ i.map (θ.app M)) := by
      rw [← i.map_comp, θ.naturality u, i.map_comp]
      change IsIso (i.map (θ.app N) ≫ i.map (G.map (Q.map u)))
      infer_instance
    let d := e.inv.app (Q.obj M) ≫ L.map u
    let t := i.map (θ.app M)
    let r := i.map ((L ⋙ P).map u)
    have hd : IsIso (t ≫ d) := by
      change IsIso (i.map (θ.app M) ≫ e.inv.app (Q.obj M) ≫ L.map (b.counit.app M))
      rw [h M]
      exact hc
    have hr : IsIso (r ≫ t) := hv
    have hi : IsIso t := by
      refine ⟨⟨d ≫ inv (t ≫ d), by rw [← Category.assoc, IsIso.hom_inv_id], ?_⟩⟩
      apply (cancel_epi (r ≫ t)).mp
      have ht' : t ≫ d ≫ inv (t ≫ d) = 𝟙 _ := by
        rw [← Category.assoc, IsIso.hom_inv_id]
      rw [Category.assoc r t, ← Category.assoc t, ht', Category.id_comp, Category.comp_id]
    have hi' : IsIso (i.map (θ.app M)) := hi
    have he : IsIso (e.inv.app (Q.obj M) ≫ L.map (b.counit.app M)) :=
      IsIso.of_isIso_fac_left (h M)
    exact IsIso.of_isIso_comp_left (e.inv.app (Q.obj M)) (L.map (b.counit.app M))
  · intro X A Y B _ _ _ _ i j Q _ _ b L R F h
    have hc := b.isIso_counit_app_iff_mem_essImage.mpr h
    exact ⟨hc, inferInstance⟩
  · let _ : Category.{0} PUnit.{2} :=
      { Hom := fun _ _ => Unit
        id := fun _ => ()
        comp := fun _ _ => ()
        id_comp := by intros; rfl
        comp_id := by intros; rfl
        assoc := by intros; rfl }
    let j : PUnit.{2} ⥤ Type := (Functor.const _).obj Empty
    let Q : Type ⥤ PUnit.{2} := (Functor.const _).obj PUnit.unit
    have sub (X : Type) : Subsingleton (Empty ⟶ X) :=
      ⟨fun f g => by ext x; exact Empty.elim x⟩
    have jf : j.Full := ⟨fun {_ _} _ => ⟨(), (sub Empty).elim _ _⟩⟩
    have jt : j.Faithful := ⟨fun _ => by rfl⟩
    let b : j ⊣ Q := Adjunction.mkOfHomEquiv
      { homEquiv := fun _ X =>
          { toFun := fun _ => ()
            invFun := fun _ => TypeCat.ofHom Empty.elim
            left_inv := fun _ => (sub X).elim _ _
            right_inv := fun _ => rfl }
        homEquiv_naturality_left_symm := fun {_ _ X} _ _ => (sub X).elim _ _
        homEquiv_naturality_right := fun _ _ => rfl }
    refine ⟨Type, Type, Type, PUnit.{2}, inferInstance, inferInstance, inferInstance,
      inferInstance, 𝟭 _, 𝟭 _, inferInstance, inferInstance, Adjunction.id,
      j, Q, jf, jt, b, 𝟭 _, 𝟭 _, Adjunction.id, j, Iso.refl _, Unit,
      ⟨Unit, ⟨Iso.refl _⟩⟩, ?_⟩
    change ¬ IsIso (b.counit.app Unit)
    intro h
    exact Empty.elim (inv (b.counit.app Unit) ())
  · intro C _ X Y S A B D pX pY f x₁ x₂ y₁ y₂ r₁ r₂ g i q a b d qc qs
      hx hy hr g₁ g₂ i₁ i₂ hq a₁ a₂ b₁ b₂ d₁ d₂ base cancel hb ha hd
    have joint {P T Z W : C} {l r : P ⟶ T} {p : T ⟶ Z}
        (h : IsPullbackSquare l r p p) {u v : W ⟶ P}
        (hl : u ≫ l = v ≫ l) (hr' : u ≫ r = v ≫ r) : u = v := by
      obtain ⟨w, _, hw⟩ := h.2 (v ≫ l) (v ≫ r) (by simp only [Category.assoc, h.1])
      exact (hw u ⟨hl, hr'⟩).trans (hw v ⟨rfl, rfl⟩).symm
    have di : d ≫ i = a := joint hx (by rw [Category.assoc, i₁, d₁, a₁])
      (by rw [Category.assoc, i₂, d₂, a₂])
    have sq : IsPullbackSquare q i b g := by
      refine ⟨joint hy ?_ ?_, ?_⟩
      · rw [Category.assoc, Category.assoc, b₁, g₁, Category.comp_id, ← Category.assoc, i₁, hq]
      · rw [Category.assoc, Category.assoc, b₂, g₂, Category.comp_id, ← Category.assoc, i₂, hq, hr.1]
      intro W u v h
      have l : (v ≫ x₁) ≫ f = u := by
        rw [Category.assoc, ← g₁, ← Category.assoc, ← h, Category.assoc, b₁, Category.comp_id]
      have r : (v ≫ x₂) ≫ f = u := by
        rw [Category.assoc, ← g₂, ← Category.assoc, ← h, Category.assoc, b₂, Category.comp_id]
      obtain ⟨w, ⟨wl, wr⟩, _⟩ := hr.2 _ _ (l.trans r.symm)
      refine ⟨w, ⟨by rw [hq, ← Category.assoc, wl, l], joint hx
        (by rw [Category.assoc, i₁, wl]) (by rw [Category.assoc, i₂, wr])⟩, ?_⟩
      intro z hz
      exact joint hr (by rw [wl, ← i₁, ← Category.assoc, hz.2])
        (by rw [wr, ← i₂, ← Category.assoc, hz.2])
    exact ⟨sq, di, cancel d i (di.symm ▸ ha) (base sq hb), hd⟩
