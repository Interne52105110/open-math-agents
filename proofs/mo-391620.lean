import OMAStatements.S_mo_391620
import Mathlib

/-!
Glue the adjusted angles using agreement on overlaps. Invert on each
patch by adding its shift back. Compact open sets are clopen.
-/

open OMA.S_mo_391620 in
theorem OMA.solution : type_of% @OMA.S_mo_391620.main := by
  classical
  constructor
  · intro n B M ι _ π _ hπ A
    constructor
    · rintro ⟨e, _, he⟩
      choose s hs h using he
      exact ⟨s, hs, fun i j x hi hj => (h i x hi).symm.trans (h j x hj)⟩
    rintro ⟨s, hs, h⟩
    choose k hk using A.cover
    let a : M → Angles n := fun x =>
      (A.chart (k (π x)) ⟨x, hk (π x)⟩).2 - s _ ⟨π x, hk (π x)⟩
    have ha (i) (x : M) (hi : π x ∈ A.patch i) :
        a x = (A.chart i ⟨x, hi⟩).2 - s i ⟨π x, hi⟩ := h _ _ x (hk _) hi
    let f : M → B × Angles n := fun x => (π x, a x)
    have inj : Function.Injective f := by
      intro x y he
      have hb : π x = π y := congrArg Prod.fst he
      obtain ⟨i, hi⟩ := A.cover (π x)
      have hj : π y ∈ A.patch i := hb ▸ hi
      have he' : a x = a y := congrArg Prod.snd he
      rw [ha i x hi, ha i y hj, show (⟨π x, hi⟩ : A.patch i) = ⟨π y, hj⟩ from
        Subtype.ext hb, sub_left_inj] at he'
      suffices (⟨x, hi⟩ : π ⁻¹' A.patch i) = ⟨y, hj⟩ from congrArg Subtype.val this
      refine (A.chart i).injective (Prod.ext (Subtype.ext ?_) he')
      exact (A.chart_base i ⟨x, hi⟩).trans (hb.trans (A.chart_base i ⟨y, hj⟩).symm)
    let g (i) (z : A.patch i × Angles n) : M :=
      ((A.chart i).symm (z.1, z.2 + s i z.1)).val
    have hg (i) (z : A.patch i × Angles n) : f (g i z) = (z.1.val, z.2) := by
      let x := (A.chart i).symm (z.1, z.2 + s i z.1)
      have hx : A.chart i x = (z.1, z.2 + s i z.1) := (A.chart i).apply_symm_apply _
      have hb := A.chart_base i x
      rw [hx] at hb
      change z.1.val = π x.val at hb
      refine Prod.ext hb.symm ?_
      change a x.val = z.2
      rw [ha i x.val x.property, show (⟨π x.val, x.property⟩ : A.patch i) = z.1 from
        Subtype.ext hb.symm, hx]
      exact add_sub_cancel_right _ _
    let e := Equiv.ofBijective f ⟨inj, fun z => ⟨g (k z.1) (⟨z.1, hk _⟩, z.2),
      hg _ _⟩⟩
    have cf : Continuous f := by
      apply hπ.prodMk
      rw [continuous_iff_continuousAt]
      intro x
      obtain ⟨i, hi⟩ := A.cover (π x)
      apply ContinuousOn.continuousAt (s := π ⁻¹' A.patch i) _ ((A.isOpen_patch i).preimage hπ |>.mem_nhds hi)
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun y : π ⁻¹' A.patch i => a y.val)
      simp_rw [fun y : π ⁻¹' A.patch i => ha i y.val y.property]
      exact (A.chart i).continuous.snd.sub ((hs i).1.comp
        ((hπ.comp continuous_subtype_val).subtype_mk fun y => y.property))
    have cg : Continuous e.symm := by
      rw [continuous_iff_continuousAt]
      intro z
      obtain ⟨i, hi⟩ := A.cover z.1
      let U : Set (B × Angles n) := Prod.fst ⁻¹' A.patch i
      apply ContinuousOn.continuousAt (s := U) _ ((A.isOpen_patch i).preimage continuous_fst |>.mem_nhds hi)
      rw [continuousOn_iff_continuous_domRestrict]
      let b : U → A.patch i := fun y => ⟨y.val.1, y.property⟩
      have cb : Continuous b := continuous_subtype_val.fst.subtype_mk _
      have eq : U.domRestrict e.symm = fun y => g i (b y, y.val.2) := by
        funext y
        apply inj
        exact (e.apply_symm_apply y.val).trans (hg i (b y, y.val.2)).symm
      rw [eq]
      exact continuous_subtype_val.comp ((A.chart i).symm.continuous.comp
        (cb.prodMk (continuous_subtype_val.snd.add ((hs i).1.comp cb))))
    exact ⟨⟨e, cf, cg⟩, fun _ => rfl, fun i => ⟨s i, hs i, ha i⟩⟩
  · intro n hn B ho hb hc
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h : IsCompact B := isCompact_iff_compactSpace.mpr hc
    rw [IsClopen.eq_univ ⟨h.isClosed, ho⟩ hb] at h
    exact noncompact_univ (Actions n) h
