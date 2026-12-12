import OMAStatements.S_mo_409690
import Mathlib

/-!
Q/Z is divisible, hence injective (Baer), which gives the extension statements.
For exactness in the middle, the range of `f` meets the compact open subgroup `U` in a
compact discrete, hence finite, set; separating its nonzero points by open subgroups gives an
open subgroup `W` meeting the range only in `0`; a character vanishing on `ker f` then factors
through `H / ker(H → P/W)` which embeds in `P/W`, and extends to `P/W` by injectivity; its kernel
contains `W`, so it is locally constant. The cokernel statement follows from the two isomorphism
theorems. For bounded exponent, a continuous character takes values in the `n`-torsion, which
meets a small open interval image only in `0`, so its kernel is open.
-/

theorem OMA.solution : type_of% @OMA.S_mo_409690.main := by
  intro H P _ _ _ _ _ hU f hd
  have baer := Module.Baer.of_divisible OMA.S_mo_409690.QModZ
  have hopen : ∀ ψ : P →+ OMA.S_mo_409690.QModZ, IsOpen (ψ.ker : Set P) →
      @Continuous P OMA.S_mo_409690.QModZ _ ⊥ ψ := by
    intro ψ hk
    refine @Continuous.mk P OMA.S_mo_409690.QModZ _ ⊥ ψ (fun s _ => ?_)
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hc : Continuous (fun y : P => y - x) := continuous_id.sub continuous_const
    have h0 : (fun y : P => y - x) ⁻¹' (ψ.ker : Set P) ∈ nhds x := by
      apply hc.continuousAt.preimage_mem_nhds
      have hx0 : x - x = 0 := sub_self x
      rw [hx0]
      exact hk.mem_nhds ψ.ker.zero_mem
    apply Filter.mem_of_superset h0
    intro y hy
    have hy' : ψ (y - x) = 0 := hy
    rw [map_sub, sub_eq_zero] at hy'
    show ψ y ∈ s
    rw [hy']
    exact hx
  have part1 : ∀ χ : f.ker →+ OMA.S_mo_409690.QModZ,
      ∃ φ : H →+ OMA.S_mo_409690.QModZ, φ.comp f.ker.subtype = χ := fun χ =>
    baer.extension_property_addMonoidHom f.ker.subtype Subtype.val_injective χ
  obtain ⟨U, hUo, hUc, hUsep⟩ := hU
  have hdisc : IsDiscrete (Set.range f) := isDiscrete_iff_discreteTopology.mpr hd
  have hd' : DiscreteTopology f.range := hd
  have hcl : IsClosed (f.range : Set P) := AddSubgroup.isClosed_of_discrete
  rw [AddMonoidHom.coe_range] at hcl
  have hKf : ((U : Set P) ∩ Set.range f).Finite :=
    (hUc.inter_right hcl).finite (hdisc.mono Set.inter_subset_right)
  have hsep : ∀ x : P, x ∈ {x : P | x ∈ (U : Set P) ∩ Set.range f ∧ x ≠ 0} →
      ∃ V : AddSubgroup P, IsOpen (V : Set P) ∧ x ∉ V := fun x hx => hUsep x hx.1.1 hx.2
  choose! V hVo hVx using hsep
  have hFfin : ({x : P | x ∈ (U : Set P) ∩ Set.range f ∧ x ≠ 0}).Finite :=
    hKf.subset (fun x hx => hx.1)
  have _ : Finite ({x : P | x ∈ (U : Set P) ∩ Set.range f ∧ x ≠ 0}) := hFfin.to_subtype
  let W : AddSubgroup P :=
    U ⊓ ⨅ x : ({x : P | x ∈ (U : Set P) ∩ Set.range f ∧ x ≠ 0}), V x.1
  have hWo : IsOpen (W : Set P) := by
    rw [AddSubgroup.coe_inf, AddSubgroup.coe_iInf]
    exact hUo.inter (isOpen_iInter_of_finite fun x => hVo x.1 x.2)
  have hWr : ∀ x ∈ W, x ∈ Set.range f → x = 0 := by
    intro x hx hxr
    by_contra h0
    have hxU : x ∈ U := (AddSubgroup.mem_inf.mp hx).1
    have hxF : x ∈ {x : P | x ∈ (U : Set P) ∩ Set.range f ∧ x ≠ 0} := ⟨⟨hxU, hxr⟩, h0⟩
    have hxV := AddSubgroup.mem_iInf.mp (AddSubgroup.mem_inf.mp hx).2 ⟨x, hxF⟩
    exact hVx x hxF hxV
  have part2 : ∀ φ : H →+ OMA.S_mo_409690.QModZ, φ.comp f.ker.subtype = 0 ↔
      ∃ ψ : OMA.S_mo_409690.ContChar P, ψ.toHom.comp f = φ := by
    intro φ
    constructor
    · intro hφ
      let q : P →+ P ⧸ W := QuotientAddGroup.mk' W
      let f' : H →+ P ⧸ W := q.comp f
      have hker : f'.ker ≤ φ.ker := by
        intro h hh
        have h1 : f h ∈ W := (QuotientAddGroup.eq_zero_iff (f h)).mp hh
        have h2 : f h = 0 := hWr (f h) h1 ⟨h, rfl⟩
        exact DFunLike.congr_fun hφ ⟨h, h2⟩
      let g0 : H ⧸ f'.ker →+ OMA.S_mo_409690.QModZ := QuotientAddGroup.lift f'.ker φ hker
      obtain ⟨e, he⟩ := baer.extension_property_addMonoidHom (QuotientAddGroup.kerLift f')
        (QuotientAddGroup.kerLift_injective f') g0
      refine ⟨⟨e.comp q, hopen _ ?_⟩, ?_⟩
      · refine AddSubgroup.isOpen_mono (H₁ := W) (fun x hx => ?_) hWo
        show e (q x) = 0
        have hq : q x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
        rw [hq, map_zero]
      · ext h
        exact DFunLike.congr_fun he (h : H ⧸ f'.ker)
    · rintro ⟨ψ, rfl⟩
      ext x
      show ψ.toHom (f x.1) = 0
      rw [AddMonoidHom.mem_ker.mp x.2, map_zero]
  refine ⟨part1, part2, ?_, ?_⟩
  · intro C _ g hg hgk
    let r : (H →+ OMA.S_mo_409690.QModZ) →+ (f.ker →+ OMA.S_mo_409690.QModZ) :=
      AddMonoidHom.mk' (fun φ => φ.comp f.ker.subtype) (fun a b => by ext; rfl)
    have hr : Function.Surjective r := by
      intro χ
      obtain ⟨φ, hφ⟩ := part1 χ
      exact ⟨φ, hφ⟩
    have hk : g.ker = r.ker := by
      ext φ
      exact (hgk φ).trans (part2 φ).symm
    let e := ((QuotientAddGroup.quotientKerEquivOfSurjective g hg).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq hk)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective r hr)
    refine ⟨e, fun φ => ?_⟩
    have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective g hg).symm (g φ) =
        (φ : (H →+ OMA.S_mo_409690.QModZ) ⧸ g.ker) :=
      (AddEquiv.symm_apply_eq _).mpr rfl
    exact congrArg (fun z => QuotientAddGroup.quotientKerEquivOfSurjective r hr
      (QuotientAddGroup.quotientAddEquivOfEq hk z)) h1
  · intro n hn hexp ψ
    constructor
    · intro hc
      exact continuous_le_rng bot_le hc
    · intro hc
      apply hopen
      let O : Set OMA.S_mo_409690.QModZ :=
        (fun y : ℚ => (y : OMA.S_mo_409690.QModZ)) '' Set.Ioo (-(1 / (2 * n : ℚ))) (1 / (2 * n))
      have hO : IsOpen O :=
        QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℚ)) _ isOpen_Ioo
      have hnq : (0 : ℚ) < n := by exact_mod_cast hn
      have hpos : (0 : ℚ) < 1 / (2 * n) := by
        apply div_pos one_pos
        linarith
      have key : (n : ℚ) * (1 / (2 * n)) = 1 / 2 := by
        rw [mul_one_div, div_eq_iff (by linarith)]
        ring
      have hker : (ψ.ker : Set P) = ψ ⁻¹' O := by
        ext p
        constructor
        · intro hp
          have hp' : ψ p = 0 := hp
          show ∃ y : ℚ, y ∈ Set.Ioo (-(1 / (2 * n : ℚ))) (1 / (2 * n)) ∧
            (y : OMA.S_mo_409690.QModZ) = ψ p
          refine ⟨0, ⟨by linarith, hpos⟩, ?_⟩
          exact (AddCircle.coe_zero (1 : ℚ)).trans hp'.symm
        · intro hp
          obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ : ∃ y : ℚ, y ∈ Set.Ioo (-(1 / (2 * n : ℚ))) (1 / (2 * n)) ∧
            (y : OMA.S_mo_409690.QModZ) = ψ p := hp
          show ψ p = 0
          have h1 : ψ (n • p) = 0 := by rw [hexp p, map_zero]
          rw [map_nsmul, ← hy, ← AddCircle.coe_nsmul] at h1
          obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).mp h1
          rw [zsmul_eq_mul, nsmul_eq_mul, mul_one] at hm
          have hb1 : (n : ℚ) * y < 1 / 2 := by
            have := mul_lt_mul_of_pos_left hy2 hnq
            linarith
          have hb2 : -(1 / 2) < (n : ℚ) * y := by
            have := mul_lt_mul_of_pos_left hy1 hnq
            linarith
          have hm1 : m < 1 := by
            have : (m : ℚ) < 1 := by linarith
            exact_mod_cast this
          have hm2 : -1 < m := by
            have : (-1 : ℚ) < m := by linarith
            exact_mod_cast this
          have hm0 : m = 0 := by omega
          rw [hm0, Int.cast_zero] at hm
          have hy0 : y = 0 := by
            rcases mul_eq_zero.mp hm.symm with h | h
            · exact absurd h hnq.ne'
            · exact h
          subst hy0
          exact hy.symm.trans (AddCircle.coe_zero (1 : ℚ))
      rw [hker]
      exact hO.preimage hc
