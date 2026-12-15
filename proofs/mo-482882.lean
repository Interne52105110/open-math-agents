import OMAStatements.S_mo_482882
import Mathlib

/-!
Apply the three subgroups lemma to the inverse image of the centralizer
in the quotient and two copies of the perfect subgroup.
The first isomorphism theorem identifies the simple image.
-/

open OMA.S_mo_482882 Subgroup QuotientGroup in
theorem OMA.solution : type_of% @OMA.S_mo_482882.main := by
  have perf {G : Type} [Group G] (H : Subgroup G) :
      _root_.commutator H = ⊤ ↔ ⁅H, H⁆ = H := by
    rw [← (map_injective H.subtype_injective).eq_iff, H.map_subtype_commutator,
      ← MonoidHom.range_eq_map, H.range_subtype]
  have ztop (G : Type) [Group G] : centerSubgroup (⊤ : Subgroup G) = center G := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_center_iff.mpr fun g => congrArg Subtype.val
        (mem_center_iff.mp hy ⟨g, mem_top g⟩)
    · intro hx
      exact ⟨⟨x, mem_top x⟩, mem_center_iff.mpr fun g =>
        Subtype.ext (mem_center_iff.mp hx g.val), rfl⟩
  have topcase (G : Type) [Group G] :
      IsNearlySimple (⊤ : Subgroup G) ↔ IsQuasisimple G := by
    have e := QuotientGroup.congr (center (⊤ : Subgroup G)) (center G)
      (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G) (ztop G)
    unfold IsNearlySimple IsQuasisimple
    rw [perf, e.isSimpleGroup_congr, ztop, coe_top, centralizer_univ]
    simp only [show (⊤ : Subgroup G).Normal from inferInstance, true_and,
      _root_.commutator_def]
  have general (G : Type) [Group G] (H : Subgroup G) (hn : IsNearlySimple H) :
      (centerSubgroup H).Normal ∧ center G ≤ centerSubgroup H ∧
        ∀ [hN : (centerSubgroup H).Normal], IsAlmostSimpleGroup (G ⧸ centerSubgroup H) := by
    obtain ⟨hH, hp, hc, hs⟩ := hn
    refine ⟨by rw [← hc]; infer_instance, (center_le_centralizer _).trans hc.le, ?_⟩
    intro hN
    let q := mk' (centerSubgroup H)
    let f := q.comp H.subtype
    have ker : f.ker = center H := by
      change ((mk' (centerSubgroup H)).comp H.subtype).ker = _
      rw [← MonoidHom.comap_ker, ker_mk', centerSubgroup, comap_map_eq_self_of_injective
        H.subtype_injective]
    have hr : f.range = H.map q := by
      unfold f
      rw [MonoidHom.range_comp, H.range_subtype]
    refine ⟨f.range, ?_, ?_, ?_, ?_⟩
    · rw [hr]
      exact hH.map q (mk'_surjective _)
    · exact ((quotientMulEquivOfEq ker.symm).trans
        (quotientKerEquivRange f)).isSimpleGroup_congr.mp hs
    · rw [perf, hr, ← map_commutator, (perf H).mp hp]
    · rw [hr]
      let K := (centralizer (H.map q : Set (G ⧸ centerSubgroup H))).comap q
      have hk : ⁅K, H⁆ ≤ centralizer (H : Set G) := by
        rw [hc, ← ker_mk' (centerSubgroup H)]
        change ⁅K, H⁆ ≤ (⊥ : Subgroup (G ⧸ centerSubgroup H)).comap q
        rw [← map_le_iff_le_comap]
        rw [map_commutator, le_bot_iff, commutator_eq_bot_iff_le_centralizer]
        exact map_comap_le _ _
      have hkh : ⁅⁅K, H⁆, H⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr hk
      have hh : ⁅⁅H, H⁆, K⁆ = ⊥ :=
        commutator_commutator_eq_bot_of_rotate (by rw [commutator_comm H K]; exact hkh) hkh
      rw [(perf H).mp hp, commutator_comm, commutator_eq_bot_iff_le_centralizer, hc] at hh
      apply eq_bot_iff.mpr
      intro y hy
      obtain ⟨x, rfl⟩ := mk'_surjective (centerSubgroup H) y
      exact mem_bot.mpr ((eq_one_iff _).mpr (hh (show x ∈ K from hy)))
  refine ⟨topcase, ?_, general, ?_⟩
  · intro G _ H hz
    have e := (quotientMulEquivOfEq hz).trans (quotientBot (G := H))
    unfold IsNearlySimple
    rw [e.isSimpleGroup_congr, centerSubgroup, hz, Subgroup.map_bot]
    tauto
  · intro G _ h
    have ht := @(general G ⊤ ((topcase G).mpr h)).2.2
    rw [ztop] at ht
    refine ⟨?_, ht⟩
    intro hc
    have hz : center G = ⊤ := eq_top_iff.mpr fun x _ => mem_center_iff.mpr fun y => hc y x
    have hs := h.2
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (G ⧸ center G)
    have allone (z : G ⧸ center G) : z = 1 := by
      obtain ⟨a, rfl⟩ := mk'_surjective (center G) z
      exact (eq_one_iff _).mpr (hz.ge (mem_top a))
    exact hxy ((allone x).trans (allone y).symm)
