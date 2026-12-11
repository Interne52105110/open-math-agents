import OMAStatements.S_mo_485705
import Mathlib

/-!
Write `J` for the supremum of the open nuclei `c ⇨ ·` over the `c` with `j c = ⊤`. An open
nucleus of `c` lies below a nucleus `k` as soon as `k c = ⊤`, so `J ≤ j`, and every value of `J`
is fixed by all these open nuclei. The fixed points of the prenucleus of a filter `F` are the
elements fixed by `c ⇨ ·` for all `c ∈ F`. If `j` has these fixed points then `j c = ⊤` on `F`,
so `J a` is fixed by `j` and `j ≤ J`. Conversely, if `j = J`, take `F = {c | j c = ⊤}`: the
elements fixed by all `c ⇨ ·`, `c ∈ F`, form a sublocale whose nucleus dominates `J`.
The density statement is the case `a = ⊥` of the description of the fixed points.
-/

theorem OMA.solution : type_of% @OMA.S_mo_485705.main := by
  intro L _ j
  have hA : ∀ (k : Nucleus L) (c : L), k c = ⊤ → OMA.S_mo_485705.openNucleus c ≤ k := by
    intro k c hc a
    show c ⇨ a ≤ k a
    calc c ⇨ a ≤ k (c ⇨ a) := Nucleus.le_apply (n := k)
      _ = k (c ⇨ a) ⊓ k c := by rw [hc, inf_top_eq]
      _ = k ((c ⇨ a) ⊓ c) := (Nucleus.map_inf (n := k)).symm
      _ ≤ k a := Nucleus.monotone (n := k) himp_inf_le
  set J : Nucleus L := ⨆ c : {c : L // j c = ⊤}, OMA.S_mo_485705.openNucleus c.val with hJ
  have hJle : J ≤ j := iSup_le fun c => hA j c.val c.property
  have hJc : ∀ c, j c = ⊤ → ∀ a, c ⇨ J a ≤ J a := by
    intro c hc a
    have h1 : OMA.S_mo_485705.openNucleus c ≤ J :=
      le_iSup (fun c : {c : L // j c = ⊤} => OMA.S_mo_485705.openNucleus c.val) ⟨c, hc⟩
    have h2 : OMA.S_mo_485705.openNucleus c (J a) ≤ J (J a) := h1 (J a)
    rw [Nucleus.idempotent] at h2
    exact h2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨F, hF, hfix⟩
    have hFtop : ∀ c ∈ F, j c = ⊤ := by
      intro c hc
      have h1 : OMA.S_mo_485705.prenucleus F (j c) = j c :=
        (hfix (j c)).mp (Nucleus.idempotent (n := j) c)
      have h2 : (⊤ : L) ≤ sSup {b | ∃ c' ∈ F, b ⊓ c' ≤ j c} :=
        le_sSup ⟨c, hc, inf_le_right.trans (Nucleus.le_apply (n := j))⟩
      exact top_le_iff.mp (h2.trans h1.le)
    apply le_antisymm _ hJle
    intro a
    have h2 : OMA.S_mo_485705.prenucleus F (J a) = J a := by
      show sSup {b | ∃ c ∈ F, b ⊓ c ≤ J a} = J a
      apply le_antisymm
      · apply sSup_le
        rintro b ⟨c, hc, hb⟩
        exact (le_himp_iff.mpr hb).trans (hJc c (hFtop c hc) a)
      · exact le_sSup ⟨⊤, hF.1, inf_le_left⟩
    have h3 : j (J a) = J a := (hfix _).mpr h2
    calc j a ≤ j (J a) := Nucleus.monotone (n := j) (Nucleus.le_apply (n := J))
      _ = J a := h3
  · intro hj
    have htop : j ⊤ = ⊤ := top_le_iff.mp (Nucleus.le_apply (n := j))
    refine ⟨{c | j c = ⊤}, ⟨htop, ?_, ?_⟩, ?_⟩
    · intro a b ha hab
      have ha' : j a = ⊤ := ha
      exact top_le_iff.mp (ha'.ge.trans (Nucleus.monotone (n := j) hab))
    · intro a b ha hb
      have ha' : j a = ⊤ := ha
      have hb' : j b = ⊤ := hb
      show j (a ⊓ b) = ⊤
      rw [Nucleus.map_inf, ha', hb', inf_top_eq]
    · intro a
      constructor
      · intro ha
        show sSup {b | ∃ c ∈ {c | j c = ⊤}, b ⊓ c ≤ a} = a
        apply le_antisymm
        · apply sSup_le
          rintro b ⟨c, hc, hb⟩
          have hc' : j c = ⊤ := hc
          calc b ≤ j b := Nucleus.le_apply (n := j)
            _ = j b ⊓ j c := by rw [hc', inf_top_eq]
            _ = j (b ⊓ c) := (Nucleus.map_inf (n := j)).symm
            _ ≤ j a := Nucleus.monotone (n := j) hb
            _ = a := ha
        · exact le_sSup ⟨⊤, htop, inf_le_left⟩
      · intro ha
        have hmem : ∀ c, j c = ⊤ → c ⇨ a ≤ a := by
          intro c hc
          have h1 : c ⇨ a ≤ sSup {b | ∃ c ∈ {c | j c = ⊤}, b ⊓ c ≤ a} :=
            le_sSup ⟨c, hc, himp_inf_le⟩
          exact h1.trans ha.le
        let S : Sublocale L :=
          { carrier := {x | ∀ c, j c = ⊤ → c ⇨ x ≤ x}
            sInf_mem' := by
              intro s hs c hc
              refine le_sInf fun x hx => ?_
              exact (himp_le_himp_left (sInf_le hx)).trans (hs hx c hc)
            himp_mem' := by
              intro x b hb c hc
              rw [himp_left_comm]
              exact himp_le_himp_left (hb c hc) }
        have hST : j ≤ S.toNucleus := by
          rw [hj]
          refine iSup_le fun c => ?_
          rw [← Nucleus.range_subset_range, Sublocale.range_toNucleus]
          intro x hx
          have hx' : c.val ⇨ x ≤ x := hx c.val c.property
          exact Nucleus.mem_range.mpr (le_antisymm hx' le_himp)
        have haS : a ∈ Set.range S.toNucleus := by
          rw [Sublocale.range_toNucleus]
          exact hmem
        have h4 : S.toNucleus a = a := Nucleus.mem_range.mp haS
        have h5 : j a ≤ S.toNucleus a := hST a
        exact le_antisymm (h5.trans h4.le) (Nucleus.le_apply (n := j))
  · intro F hF hfix
    constructor
    · intro h c hc
      have h1 : OMA.S_mo_485705.prenucleus F ⊥ = ⊥ := (hfix ⊥).mp h
      have h2 : c ⇨ ⊥ ≤ sSup {b | ∃ c ∈ F, b ⊓ c ≤ (⊥ : L)} := le_sSup ⟨c, hc, himp_inf_le⟩
      exact le_bot_iff.mp (h2.trans h1.le)
    · intro h
      apply (hfix ⊥).mpr
      show sSup {b | ∃ c ∈ F, b ⊓ c ≤ (⊥ : L)} = ⊥
      rw [eq_bot_iff]
      apply sSup_le
      rintro b ⟨c, hc, hb⟩
      exact (le_himp_iff.mpr hb).trans (h c hc).le
