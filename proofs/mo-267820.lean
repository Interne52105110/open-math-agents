import OMAStatements.S_mo_267820
import Mathlib

/-!
Use the quotient topology. The glueing relation is an equivalence, so two representatives
are identified exactly when they are related. Each chart map is continuous, injective and
open (the saturation of an open set has open slices: the set itself, and its image or
preimage under squaring on the positive ray). The two origins are distinct but cannot be
separated, since (false, x) and (true, x²) are identified for small x > 0. A metric
coefficient g₁ would satisfy g₁ x = (2x)² g₂ (x²) for x > 0, so g₁ 0 = 0 by continuity,
contradicting definiteness.
-/

open OMA.S_mo_267820 in
open Topology in
theorem OMA.solution : type_of% @OMA.S_mo_267820.main := by
  have hequiv : Equivalence GlueRel := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · rintro a b (h | ⟨ha, hb, h⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨hb, ha, h.symm⟩
    · rintro a b c (h | ⟨ha, hb, h⟩) (h' | ⟨hb', hc, h'⟩)
      · exact Or.inl (h.trans h')
      · rw [h]
        exact Or.inr ⟨hb', hc, h'⟩
      · rw [← h']
        exact Or.inr ⟨ha, hb, h⟩
      · exact Or.inr ⟨ha, hc, h.trans h'⟩
  have hmk : ∀ a b : Bool × ℝ,
      (Quot.mk GlueRel a = Quot.mk GlueRel b) ↔ GlueRel a b :=
    fun a b => Quot.eq.trans hequiv.eqvGen_iff
  have hFT : ∀ x y : ℝ, GlueRel (false, x) (true, y) ↔ 0 < x ∧ y = x ^ 2 := by
    intro x y
    constructor
    · rintro (h | ⟨hx, -, h⟩)
      · simp at h
      · have h2 : x ^ 2 = y := h
        exact ⟨hx, h2.symm⟩
    · rintro ⟨hx, rfl⟩
      exact Or.inr ⟨hx, pow_pos hx 2, rfl⟩
  have hFF : ∀ x y : ℝ, GlueRel (false, x) (false, y) → x = y := by
    rintro x y (h | ⟨hx, hy, h⟩)
    · simpa using h
    · have h2 : x ^ 2 = y ^ 2 := h
      have hx' : 0 < x := hx
      have hy' : 0 < y := hy
      nlinarith
  have hTT : ∀ x y : ℝ, GlueRel (true, x) (true, y) → x = y := by
    rintro x y (h | ⟨-, -, h⟩)
    · simpa using h
    · exact h
  have hopen : ∀ S : Set M, (∀ c : Bool, IsOpen {z : ℝ | Quot.mk GlueRel (c, z) ∈ S}) →
      IsOpen S := by
    intro S h
    have hU : Quot.mk GlueRel ⁻¹' S =
        ⋃ c : Bool, ({c} : Set Bool) ×ˢ {z : ℝ | Quot.mk GlueRel (c, z) ∈ S} := by
      ext ⟨c, z⟩
      simp
    have hO : IsOpen (Quot.mk GlueRel ⁻¹' S) := by
      rw [hU]
      exact isOpen_iUnion fun c => (isOpen_discrete _).prod (h c)
    exact isOpen_coinduced.mpr hO
  have hcont : ∀ c, Continuous (chartInv c) :=
    fun c => continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
  have hOEf : IsOpenEmbedding (chartInv false) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hcont false)
      (fun x y h => hFF x y ((hmk _ _).mp h)) ?_
    intro U hU
    apply hopen
    intro c
    cases c
    · have hs : {z : ℝ | Quot.mk GlueRel (false, z) ∈ chartInv false '' U} = U := by
        ext z
        refine ⟨fun h => ?_, fun h => ⟨z, h, rfl⟩⟩
        obtain ⟨x, hx, hxz⟩ := h
        have hxz' := hFF _ _ ((hmk _ _).mp hxz)
        rw [← hxz']
        exact hx
      rw [hs]
      exact hU
    · have hs : {z : ℝ | Quot.mk GlueRel (true, z) ∈ chartInv false '' U} =
          Set.Ioi 0 ∩ Real.sqrt ⁻¹' U := by
        ext z
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨x, hx, hxz⟩ := h
          obtain ⟨hx0, rfl⟩ := (hFT x z).mp ((hmk _ _).mp hxz)
          refine ⟨pow_pos hx0 2, ?_⟩
          show Real.sqrt (x ^ 2) ∈ U
          rw [Real.sqrt_sq hx0.le]
          exact hx
        · obtain ⟨hz, hs⟩ := h
          exact ⟨Real.sqrt z, hs, (hmk _ _).mpr ((hFT _ _).mpr
            ⟨Real.sqrt_pos.mpr hz, (Real.sq_sqrt (le_of_lt hz)).symm⟩)⟩
      rw [hs]
      exact isOpen_Ioi.inter (hU.preimage Real.continuous_sqrt)
  have hOEt : IsOpenEmbedding (chartInv true) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hcont true)
      (fun x y h => hTT x y ((hmk _ _).mp h)) ?_
    intro U hU
    apply hopen
    intro c
    cases c
    · have hs : {z : ℝ | Quot.mk GlueRel (false, z) ∈ chartInv true '' U} =
          Set.Ioi 0 ∩ (fun z : ℝ => z ^ 2) ⁻¹' U := by
        ext z
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨y, hy, hyz⟩ := h
          obtain ⟨hz0, rfl⟩ := (hFT z y).mp ((hmk _ _).mp hyz.symm)
          exact ⟨hz0, hy⟩
        · obtain ⟨hz, hs⟩ := h
          exact ⟨z ^ 2, hs, ((hmk _ _).mpr ((hFT z (z ^ 2)).mpr ⟨hz, rfl⟩)).symm⟩
      rw [hs]
      exact isOpen_Ioi.inter (hU.preimage (continuous_pow 2))
    · have hs : {z : ℝ | Quot.mk GlueRel (true, z) ∈ chartInv true '' U} = U := by
        ext z
        refine ⟨fun h => ?_, fun h => ⟨z, h, rfl⟩⟩
        obtain ⟨x, hx, hxz⟩ := h
        have hxz' := hTT _ _ ((hmk _ _).mp hxz)
        rw [← hxz']
        exact hx
      rw [hs]
      exact hU
  have hrange : Set.range (chartInv false) ∪ Set.range (chartInv true) = Set.univ := by
    refine Set.eq_univ_of_forall fun m => ?_
    obtain ⟨⟨c, x⟩, rfl⟩ := Quot.exists_rep m
    cases c
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
  have hT2 : ¬ T2Space M := by
    intro _
    have hne : chartInv false 0 ≠ chartInv true 0 := by
      intro h
      have h2 := ((hmk _ _).trans (hFT 0 0)).mp h
      exact lt_irrefl _ h2.1
    obtain ⟨U, V, hU, hV, h0U, h0V, hdisj⟩ := t2_separation hne
    have hA : chartInv false ⁻¹' U ∈ 𝓝 (0 : ℝ) := (hU.preimage (hcont false)).mem_nhds h0U
    have h0V' : (0 : ℝ) ∈ (fun x : ℝ => x ^ 2) ⁻¹' (chartInv true ⁻¹' V) := by
      show chartInv true ((0 : ℝ) ^ 2) ∈ V
      rw [zero_pow two_ne_zero]
      exact h0V
    have hB : (fun x : ℝ => x ^ 2) ⁻¹' (chartInv true ⁻¹' V) ∈ 𝓝 (0 : ℝ) :=
      ((hV.preimage (hcont true)).preimage (continuous_pow 2)).mem_nhds h0V'
    have hC : (chartInv false ⁻¹' U ∩ (fun x : ℝ => x ^ 2) ⁻¹' (chartInv true ⁻¹' V)) ∩
        Set.Ioi 0 ∈ 𝓝[>] (0 : ℝ) :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Filter.inter_mem hA hB))
        self_mem_nhdsWithin
    obtain ⟨x, ⟨hxU, hxV⟩, hx0⟩ := Filter.nonempty_of_mem hC
    have heq : chartInv false x = chartInv true (x ^ 2) :=
      (hmk _ _).mpr ((hFT x (x ^ 2)).mpr ⟨hx0, rfl⟩)
    have hxV' : chartInv false x ∈ V := by
      rw [heq]
      exact hxV
    exact Set.disjoint_left.mp hdisj hxU hxV'
  have hmet : ∀ s : ℝ, ¬ HasMetric s := by
    rintro s ⟨g₁, g₂, hg₁, hg₂, hp₁, -, hrel⟩
    have hd : ∀ x : ℝ, deriv (fun t : ℝ => t ^ 2) x = 2 * x := by
      intro x
      simp
    have ht1 : Filter.Tendsto g₁ (𝓝[>] 0) (𝓝 (g₁ 0)) :=
      hg₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hc2 : Continuous fun x : ℝ => (2 * x) ^ 2 * g₂ (x ^ 2) :=
      ((continuous_const.mul continuous_id).pow 2).mul (hg₂.comp (continuous_pow 2))
    have ht2 : Filter.Tendsto (fun x : ℝ => (2 * x) ^ 2 * g₂ (x ^ 2)) (𝓝[>] 0)
        (𝓝 ((2 * 0) ^ 2 * g₂ (0 ^ 2))) :=
      (hc2.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : g₁ =ᶠ[𝓝[>] 0] fun x : ℝ => (2 * x) ^ 2 * g₂ (x ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [hrel x hx, hd]
    have h0 := tendsto_nhds_unique (ht1.congr' hev) ht2
    have h1 := hp₁ 0
    rw [h0] at h1
    simp at h1
  exact ⟨inferInstance, hOEf, hOEt, hrange, fun x y => (hmk _ _).trans (hFT x y),
    (contDiff_id.pow 2).contDiffOn,
    fun x hx => (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt, hT2, hmet 1, hmet (-1)⟩
