import OMAStatements.S_arxiv_2208_12762
import Mathlib

/-!
The order isomorphisms induced by φ and by φ × φ on subgroups commute with joins, meets,
products, cyclic subgroups, membership of (x, y) and projection to the second factor. Transporting
the witness E along φ × φ (forwards, or backwards through the inverse order isomorphism) and using
the invariance hypothesis on F gives both equivalences.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12762.main := by
  intro S _ F T s φ hT hF
  have hm : ∀ (P : Subgroup S) (u : S), u ∈ φ.mapSubgroup P ↔ φ.symm u ∈ P :=
    fun _ _ => Subgroup.mem_map_equiv
  have hM : ∀ (R : Subgroup (S × S)) (u v : S),
      (u, v) ∈ (φ.prodCongr φ).mapSubgroup R ↔ (φ.symm u, φ.symm v) ∈ R :=
    fun _ _ _ => Subgroup.mem_map_equiv
  have ha : ∀ (P : Subgroup S) (x : S), φ.mapSubgroup (P ⊔ Subgroup.closure {x})
      = φ.mapSubgroup P ⊔ Subgroup.closure {φ x} := by
    intro P x
    rw [map_sup]
    congr 1
    rw [MulEquiv.coe_mapSubgroup, MonoidHom.map_closure, Set.image_singleton]
    rfl
  have hb : ∀ P Q : Subgroup S, (φ.prodCongr φ).mapSubgroup (P.prod Q)
      = (φ.mapSubgroup P).prod (φ.mapSubgroup Q) := by
    intro P Q
    ext ⟨u, v⟩
    simp only [hM, Subgroup.mem_prod, hm]
  have hc : ∀ (E : Subgroup (S × S)) (x y : S),
      (φ x, φ y) ∈ (φ.prodCongr φ).mapSubgroup E ↔ (x, y) ∈ E := by
    intro E x y
    rw [hM, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  have he : ∀ R : Subgroup (S × S),
      ((φ.prodCongr φ).mapSubgroup R).map (MonoidHom.snd S S)
        = φ.mapSubgroup (R.map (MonoidHom.snd S S)) := by
    intro R
    ext u
    rw [hm, Subgroup.mem_map, Subgroup.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, hp, rfl⟩
      exact ⟨_, (hM R a b).1 hp, rfl⟩
    · rintro ⟨⟨a, b⟩, hp, hb⟩
      refine ⟨(φ a, φ b), (hc R a b).2 hp, ?_⟩
      change φ b = u
      change b = φ.symm u at hb
      rw [hb, MulEquiv.apply_symm_apply]
  refine ⟨fun P Q R => ?_, fun R => ?_⟩
  · unfold OMA.S_arxiv_2208_12762.centralizerGraph
    rw [hF]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨E', hE', hs, hR⟩
      refine ⟨(φ.prodCongr φ).mapSubgroup.symm E', ?_, ?_, ?_⟩
      · rw [← hF, OrderIso.apply_symm_apply, ha, ha]
        exact hE'
      · rw [← hc, OrderIso.apply_symm_apply]
        exact hs
      · apply (φ.prodCongr φ).mapSubgroup.injective
        rw [hR, map_inf, hb, OrderIso.apply_symm_apply]
    · rintro ⟨E, hE, hs, hR⟩
      refine ⟨(φ.prodCongr φ).mapSubgroup E, ?_, (hc E s s).2 hs, ?_⟩
      · rw [← ha, ← ha, hF]
        exact hE
      · rw [hR, map_inf, hb]
  · unfold OMA.S_arxiv_2208_12762.weylStabilizerGraph
    refine and_congr ?_ (and_congr ?_ (hc R s s))
    · have h := hF T T R
      rwa [hT] at h
    · rw [he]
      constructor
      · intro h
        apply φ.mapSubgroup.injective
        rw [h, hT]
      · intro h
        rw [h, hT]
