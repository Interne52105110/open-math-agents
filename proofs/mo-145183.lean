import OMAStatements.S_mo_145183
import Mathlib

/-!
Part (1) and (2) are diagram chasing in the quotient groups. For (3), the push map has kernel
exactly the geometric subgroup (a section sending a target point to a chosen preimage shows
every cycle is congruent modulo geometric cycles to a lift of its image), and the lifting
hypothesis gives S contained in the image of R. For (4), the geometric subgroup is trivial.
-/

theorem OMA.solution : type_of% @OMA.S_mo_145183.main := by
  intro A B U V image degree divUp divDown compat p R S q F
  have hF : ∀ x, F (q x) = QuotientAddGroup.mk' S (p x) := fun x => rfl
  have hq : Function.Surjective q := QuotientAddGroup.mk'_surjective R
  have hker : ∀ x, q x ∈ F.ker ↔ p x ∈ S := by
    intro x
    rw [AddMonoidHom.mem_ker, hF, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  have hqeq : ∀ x y, q x = q y ↔ x - y ∈ R := fun x y => QuotientAddGroup.eq_iff_sub_mem
  have h1 : F.ker = (S.comap p).map q := by
    ext z
    obtain ⟨x, rfl⟩ := hq z
    rw [hker, AddSubgroup.mem_map]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rw [← hker, ← hyx, hker]
      exact hy
  have hR : R.map p ≤ p.range := by
    rintro _ ⟨r, -, rfl⟩
    exact ⟨r, rfl⟩
  have h2 : F.ker = p.ker.map q ↔ S ⊓ p.range = R.map p := by
    constructor
    · intro h
      refine le_antisymm ?_ (le_inf compat hR)
      rintro s ⟨hs, x, rfl⟩
      have hx : q x ∈ p.ker.map q := by
        rw [← h, hker]
        exact hs
      obtain ⟨y, hy, hyx⟩ := hx
      refine ⟨x - y, (hqeq x y).mp hyx.symm, ?_⟩
      rw [map_sub, AddMonoidHom.mem_ker.mp hy, sub_zero]
    · intro h
      ext z
      obtain ⟨x, rfl⟩ := hq z
      rw [hker, AddSubgroup.mem_map]
      constructor
      · intro hx
        have hx' : p x ∈ R.map p := by
          rw [← h]
          exact ⟨hx, x, rfl⟩
        obtain ⟨r, hr, hrx⟩ := hx'
        refine ⟨x - r, ?_, ?_⟩
        · rw [AddMonoidHom.mem_ker, map_sub, hrx, sub_self]
        · exact (hqeq (x - r) x).mpr (by rw [sub_sub_cancel_left]; exact neg_mem hr)
      · rintro ⟨y, hy, hyx⟩
        rw [← hker, ← hyx, hker, AddMonoidHom.mem_ker.mp hy]
        exact zero_mem S
  have hp : ∀ a n, p (Finsupp.single a n) = match image a with
      | none => 0
      | some b => Finsupp.single b ((degree a : ℤ) * n) := by
    intro a n
    show Finsupp.liftAddHom _ (Finsupp.single a n) = _
    rw [Finsupp.liftAddHom_apply_single]
    cases image a <;> rfl
  have hpn : ∀ a n, image a = none → p (Finsupp.single a n) = 0 := by
    intro a n h
    have := hp a n
    rw [h] at this
    exact this
  have hps : ∀ a b n, image a = some b →
      p (Finsupp.single a n) = Finsupp.single b ((degree a : ℤ) * n) := by
    intro a b n h
    have := hp a n
    rw [h] at this
    exact this
  have h3 : (∀ a b, image a = some b → degree a = 1) →
      (∀ v, ∃ u, p (divUp u) = divDown v) →
      F.ker = (OMA.S_mo_145183.geometric image).map q := by
    intro hdeg hsurj
    have hS : S ≤ R.map p := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨v, rfl⟩
      obtain ⟨u, hu⟩ := hsurj v
      have hmem : divUp u ∈ R := AddSubgroup.subset_closure (Set.mem_range_self u)
      exact ⟨divUp u, hmem, hu⟩
    have hgeo1 : OMA.S_mo_145183.geometric image ≤ p.ker := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro x (⟨a, ha, rfl⟩ | ⟨a, a', b, ha, ha', rfl⟩)
      · exact AddMonoidHom.mem_ker.mpr (hpn a 1 ha)
      · refine AddMonoidHom.mem_ker.mpr ?_
        show p (Finsupp.single a 1 - Finsupp.single a' 1) = 0
        rw [map_sub, hps a b 1 ha, hps a' b 1 ha', hdeg a b ha, hdeg a' b ha', sub_self]
    have hgeo2 : p.ker ≤ OMA.S_mo_145183.geometric image := by
      classical
      let σ : B → OMA.S_mo_145183.Cycles A := fun b =>
        if h : ∃ a, image a = some b then Finsupp.single h.choose 1 else 0
      let T : OMA.S_mo_145183.Cycles B →+ OMA.S_mo_145183.Cycles A :=
        Finsupp.liftAddHom fun b => (smulAddHom ℤ (OMA.S_mo_145183.Cycles A)).flip (σ b)
      have hT : ∀ b n, T (Finsupp.single b n) = n • σ b := by
        intro b n
        show Finsupp.liftAddHom _ (Finsupp.single b n) = _
        exact Finsupp.liftAddHom_apply_single _ b n
      have hx : ∀ x : OMA.S_mo_145183.Cycles A,
          x - T (p x) ∈ OMA.S_mo_145183.geometric image := by
        intro x
        induction x using Finsupp.induction_linear with
        | zero =>
          rw [map_zero, map_zero, sub_zero]
          exact zero_mem _
        | add x y hx1 hy1 =>
          rw [map_add, map_add, add_sub_add_comm]
          exact add_mem hx1 hy1
        | single a n =>
          cases h : image a with
          | none =>
            rw [hpn a n h, map_zero, sub_zero]
            have : Finsupp.single a n = n • Finsupp.single a (1 : ℤ) := by
              simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
            rw [this]
            have hg : OMA.S_mo_145183.basis a ∈ OMA.S_mo_145183.geometric image :=
              AddSubgroup.subset_closure (Or.inl ⟨a, h, rfl⟩)
            exact zsmul_mem hg n
          | some b =>
            have hb : ∃ a, image a = some b := ⟨a, h⟩
            rw [hps a b n h, hdeg a b h, Nat.cast_one, one_mul, hT]
            have hσ : σ b = Finsupp.single hb.choose 1 := dif_pos hb
            rw [hσ]
            have : Finsupp.single a n - n • Finsupp.single hb.choose (1 : ℤ) =
                n • (Finsupp.single a 1 - Finsupp.single hb.choose 1) := by
              simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
            rw [this]
            have hg : OMA.S_mo_145183.basis a - OMA.S_mo_145183.basis hb.choose ∈
                OMA.S_mo_145183.geometric image :=
              AddSubgroup.subset_closure (Or.inr ⟨a, hb.choose, b, h, hb.choose_spec, rfl⟩)
            exact zsmul_mem hg n
      intro x hx0
      have := hx x
      rw [AddMonoidHom.mem_ker.mp hx0, map_zero, sub_zero] at this
      exact this
    have hkerp : p.ker = OMA.S_mo_145183.geometric image := le_antisymm hgeo2 hgeo1
    rw [← hkerp]
    exact h2.mpr (le_antisymm (inf_le_left.trans hS) (le_inf compat hR))
  refine ⟨h1, h2, h3, ?_⟩
  rintro ⟨e, he⟩ hsurj
  have hk := h3 (fun a _ _ => (he a).2) hsurj
  have hbot : OMA.S_mo_145183.geometric image = ⊥ := by
    refine le_bot_iff.mp ((AddSubgroup.closure_le _).mpr ?_)
    rintro x (⟨a, ha, rfl⟩ | ⟨a, a', b, ha, ha', rfl⟩)
    · rw [(he a).1] at ha
      exact absurd ha (Option.some_ne_none _)
    · have hee : some (e a) = some (e a') :=
        ((he a).1.symm.trans ha).trans (ha'.symm.trans (he a').1)
      rw [e.injective (Option.some.inj hee), sub_self]
      exact zero_mem _
  rw [hbot, AddSubgroup.map_bot] at hk
  exact (AddMonoidHom.ker_eq_bot_iff F).mp hk
