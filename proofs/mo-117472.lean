import OMAStatements.S_mo_117472
import Mathlib

/-!
Both chain maps are `2 • 𝟙` in every degree, which is an isomorphism with inverse `(1/2) • 𝟙`.
Consecutive differentials alternate between `𝟙` and `0`, so in every degree where one adjacent
differential is `𝟙` and the other `0`, the short complex is exact (the identity is epi or mono),
hence the homology vanishes. In degree `0` of the complex starting with `0`, both adjacent
differentials vanish, so homology `0` is identified with `ℚ` through `homologyπ` and `iCycles`,
and naturality of these maps turns the homology map into `2 • 𝟙`.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_117472.main := by
  have hd : ∀ (start : Bool) (n : ℕ), (OMA.S_mo_117472.rowComplex start).d (n + 1) n =
      OMA.S_mo_117472.alternatingDifferential start n :=
    fun start n => ChainComplex.of_d (fun _ => OMA.S_mo_117472.RationalLine)
      (OMA.S_mo_117472.alternatingDifferential start) n
  have key : ∀ (start : Bool) (n : ℕ),
      (OMA.S_mo_117472.alternatingDifferential start n = 𝟙 _ ∧
        OMA.S_mo_117472.alternatingDifferential start (n + 1) = 0) ∨
      (OMA.S_mo_117472.alternatingDifferential start n = 0 ∧
        OMA.S_mo_117472.alternatingDifferential start (n + 1) = 𝟙 _) := by
    intro start n
    have hp : (n + 1) % 2 = 0 ↔ ¬ n % 2 = 0 := by omega
    cases start <;> by_cases hn : n % 2 = 0 <;>
      simp [OMA.S_mo_117472.alternatingDifferential, hp, hn]
  have hz : ∀ (start : Bool) (n : ℕ),
      IsZero ((OMA.S_mo_117472.rowComplex start).homology (n + 1)) := by
    intro start n
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (ChainComplex.prev ℕ (n + 1))
        (ChainComplex.next_nat_succ n)]
    rcases key start n with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hf : (OMA.S_mo_117472.rowComplex start).d (n + 1 + 1) (n + 1) = 0 :=
        (hd start (n + 1)).trans h2
      have hg : (OMA.S_mo_117472.rowComplex start).d (n + 1) n = 𝟙 _ := (hd start n).trans h1
      refine (ShortComplex.exact_iff_mono (hf := hf)).mpr ?_
      show Mono ((OMA.S_mo_117472.rowComplex start).d (n + 1) n)
      rw [hg]
      exact (inferInstance : Mono (𝟙 OMA.S_mo_117472.RationalLine))
    · have hg : (OMA.S_mo_117472.rowComplex start).d (n + 1) n = 0 := (hd start n).trans h1
      have hf : (OMA.S_mo_117472.rowComplex start).d (n + 1 + 1) (n + 1) = 𝟙 _ :=
        (hd start (n + 1)).trans h2
      refine (ShortComplex.exact_iff_epi (hg := hg)).mpr ?_
      show Epi ((OMA.S_mo_117472.rowComplex start).d (n + 1 + 1) (n + 1))
      rw [hf]
      exact (inferInstance : Epi (𝟙 OMA.S_mo_117472.RationalLine))
  have h00 : ∀ start : Bool, (OMA.S_mo_117472.rowComplex start).d 0 0 = 0 :=
    fun start => (OMA.S_mo_117472.rowComplex start).shape 0 0 (by simp)
  have a0t : OMA.S_mo_117472.alternatingDifferential true 0 = 𝟙 _ := by
    simp [OMA.S_mo_117472.alternatingDifferential]
  have a0f : OMA.S_mo_117472.alternatingDifferential false 0 = 0 := by
    simp [OMA.S_mo_117472.alternatingDifferential]
  refine ⟨fun n => ⟨rfl, ?_⟩, ?_, fun n => hz false n, ?_⟩
  · show IsIso ((2 : ℚ) • 𝟙 OMA.S_mo_117472.RationalLine)
    refine ⟨⟨(1 / 2 : ℚ) • 𝟙 _, ?_, ?_⟩⟩
    · rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      norm_num
    · rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      norm_num
  · intro n
    cases n with
    | zero =>
      rw [← HomologicalComplex.exactAt_iff_isZero_homology,
        HomologicalComplex.exactAt_iff' _ 1 0 0 (ChainComplex.prev ℕ 0)
          ChainComplex.next_nat_zero]
      refine (ShortComplex.exact_iff_epi (hg := h00 true)).mpr ?_
      have hf : (OMA.S_mo_117472.rowComplex true).d (0 + 1) 0 = 𝟙 _ := (hd true 0).trans a0t
      show Epi ((OMA.S_mo_117472.rowComplex true).d (0 + 1) 0)
      rw [hf]
      exact (inferInstance : Epi (𝟙 OMA.S_mo_117472.RationalLine))
    | succ n => exact hz true n
  · have h10 : (OMA.S_mo_117472.rowComplex false).d (0 + 1) 0 = 0 := (hd false 0).trans a0f
    have gen : ∃ e : (OMA.S_mo_117472.rowComplex false).homology 0 ≅
        (OMA.S_mo_117472.rowComplex false).X 0,
        HomologicalComplex.homologyMap (OMA.S_mo_117472.doubleMap false) 0 ≫ e.hom =
          e.hom ≫ (OMA.S_mo_117472.doubleMap false).f 0 := by
      refine ⟨((OMA.S_mo_117472.rowComplex false).isoHomologyπ (0 + 1) 0
          (ChainComplex.prev ℕ 0) h10).symm ≪≫
        (OMA.S_mo_117472.rowComplex false).iCyclesIso 0 0 ChainComplex.next_nat_zero (h00 false),
        ?_⟩
      rw [← cancel_epi ((OMA.S_mo_117472.rowComplex false).homologyπ 0)]
      simp only [Iso.trans_hom, Iso.symm_hom, HomologicalComplex.iCyclesIso_hom, Category.assoc,
        HomologicalComplex.homologyπ_naturality_assoc,
        HomologicalComplex.isoHomologyπ_hom_inv_id_assoc, HomologicalComplex.cyclesMap_i]
    exact gen
