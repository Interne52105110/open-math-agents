import OMAStatements.S_mo_110052
import Mathlib

/-!
Let S = U \ {p}. Over S the map q is injective, so q restricts to a continuous closed bijection
q⁻¹(S) → S, i.e. a homeomorphism, and q sends open subsets of q⁻¹(S) to open sets.
If a homeomorphism h moved p to p' = h p ∈ S, with fibre {x'}, we show that the fibre
K = q⁻¹(p) is cellular. Given an open O ⊇ K, the set V = Z \ q(M \ O) is an open neighbourhood
of p with q⁻¹(V) ⊆ O. Choose a collar (W, D) at x' inside q⁻¹(S ∩ h(V ∩ U)), and transport it:
W* = q⁻¹ h⁻¹ q(W), D* = q⁻¹ h⁻¹ q(D). Then (W*, D*) is a collar (D* ≅ D through q, h and the
inverse of q over S), so W* is a ball by the Schoenflies hypothesis, K lies in its interior and
W* ⊆ O. This contradicts non-cellularity. For a connected family of homeomorphisms, the set of
parameters fixing p is closed and, by the first part, equal to the open preimage of U.
-/

theorem OMA.solution : type_of% @OMA.S_mo_110052.main := by
  intro M Z _ _ _ hsmall hball q hqc hqcl hqs p U hU hpU hsimple hnc
  have hSo : IsOpen (U \ {p}) := hU.sdiff isClosed_singleton
  have hinj : ∀ x z, q x ∈ U \ {p} → q x = q z → x = z := hsimple
  have L1 : ∀ A : Set M, (∀ a ∈ A, q a ∈ U \ {p}) → IsOpen A → IsOpen (q '' A) := by
    intro A hA hAo
    have hEq : q '' A = (U \ {p}) ∩ (q '' Aᶜ)ᶜ := by
      ext z
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨hA a ha, ?_⟩
        rintro ⟨b, hb, hqb⟩
        exact hb (hinj a b (hA a ha) hqb.symm ▸ ha)
      · rintro ⟨_, hz'⟩
        obtain ⟨a, rfl⟩ := hqs z
        by_contra hna
        exact hz' ⟨a, fun ha => hna ⟨a, ha, rfl⟩, rfl⟩
    rw [hEq]
    exact hSo.inter (hqcl _ hAo.isClosed_compl).isOpen_compl
  let qS : ↥(q ⁻¹' (U \ {p})) → ↥(U \ {p}) := (U \ {p}).restrictPreimage q
  have hqSbij : Function.Bijective qS := by
    constructor
    · intro a b hab
      exact Subtype.ext (hinj a b a.2 (congrArg Subtype.val hab))
    · intro z
      obtain ⟨a, ha⟩ := hqs z.val
      exact ⟨⟨a, by show q a ∈ U \ {p}; rw [ha]; exact z.2⟩, Subtype.ext ha⟩
  let Qh : ↥(q ⁻¹' (U \ {p})) ≃ₜ ↥(U \ {p}) :=
    (Equiv.ofBijective qS hqSbij).toHomeomorphOfContinuousClosed hqc.restrictPreimage
      (hqcl.restrictPreimage _)
  let g : ↥(U \ {p}) → M := fun z => (Qh.symm z).val
  have hgc : Continuous g := continuous_subtype_val.comp Qh.symm.continuous
  have hgq : ∀ z, q (g z) = z.val := fun z => congrArg Subtype.val (Qh.apply_symm_apply z)
  have hgS : ∀ z, q (g z) ∈ U \ {p} := fun z => (Qh.symm z).2
  have part1 : ∀ hh : Z ≃ₜ Z, hh p ∈ U → hh p = p := by
    intro hh hhU
    by_contra hne
    apply hnc
    intro O hO hKO
    have hVo : IsOpen (q '' Oᶜ)ᶜ := (hqcl _ hO.isClosed_compl).isOpen_compl
    have hpV : p ∉ q '' Oᶜ := by
      rintro ⟨x, hx, hxp⟩
      exact hx (hKO hxp)
    have hVO : ∀ x, q x ∉ q '' Oᶜ → x ∈ O := fun x hx =>
      Classical.byContradiction (fun hxO => hx ⟨x, hxO, rfl⟩)
    have hp'S : hh p ∈ U \ {p} := ⟨hhU, hne⟩
    obtain ⟨x', hx'⟩ := hqs (hh p)
    have hx'S : q x' ∈ U \ {p} := by
      rw [hx']
      exact hp'S
    let O' : Set M := q ⁻¹' ((U \ {p}) ∩ hh.symm ⁻¹' ((q '' Oᶜ)ᶜ ∩ U))
    have hO'o : IsOpen O' :=
      hqc.isOpen_preimage _ (hSo.inter (hh.symm.continuous.isOpen_preimage _ (hVo.inter hU)))
    have hx'O' : x' ∈ O' := by
      show q x' ∈ (U \ {p}) ∩ hh.symm ⁻¹' ((q '' Oᶜ)ᶜ ∩ U)
      rw [hx']
      refine ⟨hp'S, ?_⟩
      show hh.symm (hh p) ∈ (q '' Oᶜ)ᶜ ∩ U
      rw [Homeomorph.symm_apply_apply]
      exact ⟨hpV, hpU⟩
    obtain ⟨W, D, ⟨hWc, hDo, hWD, e, he⟩, hx'W, hx'D, hWO', hDO'⟩ := hsmall x' O' hO'o hx'O'
    have hWS : ∀ y ∈ W, q y ∈ U \ {p} := fun y hy => (hWO' hy).1
    have hDS : ∀ y ∈ D, q y ∈ U \ {p} := fun y hy => (hDO' hy).1
    have hWT : ∀ y ∈ W, hh.symm (q y) ∈ (q '' Oᶜ)ᶜ ∩ U := fun y hy => (hWO' hy).2
    have hDT : ∀ y ∈ D, hh.symm (q y) ∈ (q '' Oᶜ)ᶜ ∩ U := fun y hy => (hDO' hy).2
    have hDp' : ∀ y ∈ D, q y ≠ hh p := by
      intro y hy hyp
      have hxy : x' = y := hinj x' y hx'S (hx'.trans hyp.symm)
      exact hx'D (hxy ▸ hy)
    let Ws : Set M := q ⁻¹' (hh ⁻¹' (q '' W))
    let Ds : Set M := q ⁻¹' (hh ⁻¹' (q '' D))
    have hWsc : IsClosed Ws := (hqcl W hWc).preimage (hh.continuous.comp hqc)
    have hDso : IsOpen Ds := (L1 D hDS hDo).preimage (hh.continuous.comp hqc)
    have hIo : IsOpen (q '' interior W) :=
      L1 _ (fun y hy => hWS y (interior_subset hy)) isOpen_interior
    have hIs : q ⁻¹' (hh ⁻¹' (q '' interior W)) ⊆ interior Ws := by
      refine interior_maximal (fun x hx => ?_) (hIo.preimage (hh.continuous.comp hqc))
      obtain ⟨y, hy, hyx⟩ := hx
      exact ⟨y, interior_subset hy, hyx⟩
    have hzS : ∀ x : Ds, hh (q x.val) ∈ U \ {p} := by
      intro x
      obtain ⟨y, hy, hyx⟩ := x.2
      rw [← hyx]
      exact hDS y hy
    have hzS' : ∀ y : D, hh.symm (q y.val) ∈ U \ {p} := by
      rintro ⟨y, hy⟩
      refine ⟨(hDT y hy).2, fun h0 => hDp' y hy ?_⟩
      rw [Set.mem_singleton_iff] at h0
      rw [← h0, Homeomorph.apply_symm_apply]
    have hΨmem : ∀ x : Ds, g ⟨_, hzS x⟩ ∈ D := by
      intro x
      obtain ⟨y, hy, hyx⟩ := x.2
      have hyg : y = g ⟨_, hzS x⟩ :=
        hinj y _ (hDS y hy) (by rw [hgq]; exact hyx)
      rw [← hyg]
      exact hy
    have hΨ'mem : ∀ y : D, g ⟨_, hzS' y⟩ ∈ Ds := by
      intro y
      show hh (q (g ⟨_, hzS' y⟩)) ∈ q '' D
      rw [hgq]
      exact ⟨y.val, y.2, (hh.apply_symm_apply (q y.val)).symm⟩
    let Φ : Ds ≃ₜ D :=
      { toFun := fun x => ⟨g ⟨_, hzS x⟩, hΨmem x⟩
        invFun := fun y => ⟨g ⟨_, hzS' y⟩, hΨ'mem y⟩
        left_inv := fun x => Subtype.ext (hinj _ _ (hgS _)
          (by simp only [hgq, Homeomorph.symm_apply_apply]))
        right_inv := fun y => Subtype.ext (hinj _ _ (hgS _)
          (by simp only [hgq, Homeomorph.apply_symm_apply]))
        continuous_toFun := Continuous.subtype_mk (hgc.comp (Continuous.subtype_mk
          (hh.continuous.comp (hqc.comp continuous_subtype_val)) (fun x => hzS x)))
          (fun x => hΨmem x)
        continuous_invFun := Continuous.subtype_mk (hgc.comp (Continuous.subtype_mk
          (hh.symm.continuous.comp (hqc.comp continuous_subtype_val)) (fun y => hzS' y)))
          (fun y => hΨ'mem y) }
    have hiff : ∀ x : Ds, x.val ∈ Ws ↔ ‖((Φ.trans e) x).val‖ ≤ 1 := by
      intro x
      refine Iff.trans ?_ (he (Φ x))
      constructor
      · rintro ⟨y, hyW, hyq⟩
        have hy0 : y = (Φ x).val := hinj y _ (hWS y hyW) (by rw [hyq]; exact (hgq ⟨_, hzS x⟩).symm)
        rw [← hy0]
        exact hyW
      · intro hx
        exact ⟨_, hx, hgq ⟨_, hzS x⟩⟩
    have hcond : ∀ x ∈ Ws, x ∈ Ds ∨ x ∈ interior Ws := by
      rintro x ⟨y, hyW, hyq⟩
      rcases hWD y hyW with hyD | hyI
      · exact Or.inl ⟨y, hyD, hyq⟩
      · exact Or.inr (hIs ⟨y, hyI, hyq⟩)
    have hcol : OMA.S_mo_110052.Collar Ws Ds := by
      unfold OMA.S_mo_110052.Collar
      exact ⟨hWsc, hDso, hcond, Φ.trans e, hiff⟩
    refine ⟨Ws, ?_, ?_, hball Ws Ds hcol⟩
    · intro x hx
      apply hIs
      have hxp : q x = p := hx
      show hh (q x) ∈ q '' interior W
      rw [hxp]
      exact ⟨x', hx'W, hx'⟩
    · rintro x ⟨y, hyW, hyq⟩
      apply hVO
      have h1 := (hWT y hyW).1
      rw [hyq, Homeomorph.symm_apply_apply] at h1
      exact h1
  refine ⟨part1, ?_⟩
  intro I _ _ hI hcont i hi j
  have hA : IsClopen {k | hI k p = p} := by
    constructor
    · exact isClosed_eq hcont continuous_const
    · have hEq : {k | hI k p = p} = (fun k => hI k p) ⁻¹' U := by
        ext k
        constructor
        · intro hk
          have hk' : hI k p = p := hk
          show hI k p ∈ U
          rw [hk']
          exact hpU
        · intro hk
          exact part1 (hI k) hk
      rw [hEq]
      exact hU.preimage hcont
  have hj : j ∈ {k | hI k p = p} := (hA.eq_univ ⟨i, hi⟩) ▸ Set.mem_univ j
  exact hj
