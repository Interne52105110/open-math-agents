import OMAStatements.S_mo_135747
import Mathlib

/-!
The statement is false. Take the constant sequence of the trivial one-dimensional representation
and the trivial two-dimensional representation as limit. Every matrix coefficient of the limit is
a constant, which is a matrix coefficient of the trivial character, so Fell convergence holds.
For a smooth bump function f near the identity (its support stays among invertible matrices, so
it is compactly supported on GL(2,ℝ)) the characters are ∫ f and 2 ∫ f, and ∫ f > 0 for any Haar
measure. So the characters do not converge, and no truth value can make the three conditions
equivalent.
-/

open scoped Matrix.Norms.Operator ContDiff in
open MeasureTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135747.main) := by
  intro H
  let _ : MeasurableSpace OMA.S_mo_135747.G := borel _
  have hBorel : BorelSpace OMA.S_mo_135747.G := ⟨rfl⟩
  let ρ0 : OMA.S_mo_135747.Rep 1 := ⟨1, continuous_const⟩
  let π0 : OMA.S_mo_135747.Rep 2 := ⟨1, continuous_const⟩
  have hirr : OMA.S_mo_135747.Irreducible ρ0 := by
    unfold OMA.S_mo_135747.Irreducible
    refine ⟨one_pos, fun W _ => ?_⟩
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      have hv : v 0 ≠ 0 := by
        intro h
        apply hv0
        funext i
        rw [Subsingleton.elim i 0]
        exact h
      refine eq_top_iff.mpr (fun u _ => ?_)
      have hu : u = (u 0 * (v 0)⁻¹) • v := by
        funext i
        rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv,
          mul_one]
      rw [hu]
      exact W.smul_mem _ hvW
  have hFell : OMA.S_mo_135747.FellConverges (fun _ => ρ0) π0 := by
    intro v w
    refine ⟨fun _ _ => ∑ i, star (w i) * v i, fun _ _ => 1, ?_⟩
    intro u hu x
    refine ⟨Set.univ, Filter.univ_mem, Filter.Eventually.of_forall (fun n y _ => ?_)⟩
    have hy : OMA.S_mo_135747.coefficient ρ0 (fun _ => ∑ i, star (w i) * v i) (fun _ => 1) y =
        OMA.S_mo_135747.coefficient π0 v w y := by
      simp [OMA.S_mo_135747.coefficient, ρ0, π0]
    show (OMA.S_mo_135747.coefficient π0 v w y,
      OMA.S_mo_135747.coefficient ρ0 (fun _ => ∑ i, star (w i) * v i) (fun _ => 1) y) ∈ u
    rw [hy]
    exact refl_mem_uniformity hu
  obtain ⟨φ, hφs, hφc, hφd, hφr, hφ1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Metric.ball_mem_nhds (1 : OMA.S_mo_135747.Ambient) (by norm_num : (0:ℝ) < 1/2))
  let fr : OMA.S_mo_135747.G → ℝ := fun g => φ g.val
  have hcont : Continuous fr := hφd.continuous.comp Units.continuous_val
  have hsub : tsupport φ ⊆ Set.range (Units.val : OMA.S_mo_135747.G → OMA.S_mo_135747.Ambient) := by
    intro M hM
    have hM' := hφs hM
    rw [Metric.mem_ball, dist_eq_norm] at hM'
    have h1 : ‖1 - M‖ < 1 := by
      rw [norm_sub_rev]
      linarith
    exact ⟨Units.oneSub (1 - M) h1, by rw [Units.val_oneSub, sub_sub_cancel]⟩
  have hK : IsCompact (Units.val ⁻¹' tsupport φ : Set OMA.S_mo_135747.G) :=
    (Units.isOpenEmbedding_val (R := OMA.S_mo_135747.Ambient)).isInducing.isCompact_preimage'
      hφc hsub
  have hfr_cs : HasCompactSupport fr :=
    HasCompactSupport.intro' hK hK.isClosed
      (fun g hg => image_eq_zero_of_notMem_tsupport (x := g.val) (f := φ) hg)
  let f : OMA.S_mo_135747.G → ℂ := fun g => (fr g : ℂ)
  have hTest : OMA.S_mo_135747.IsTestFunction f := by
    unfold OMA.S_mo_135747.IsTestFunction
    exact ⟨hfr_cs.comp_left Complex.ofReal_zero, fun M => (φ M : ℂ),
      (Complex.ofRealCLM.contDiff.comp hφd).contDiffOn, fun _ => rfl⟩
  have key : ∀ (μ : Measure OMA.S_mo_135747.G) [μ.IsHaarMeasure], False := by
    intro μ _
    obtain ⟨P, h1, h2⟩ := H (fun _ => ρ0) π0 (fun _ => hirr) (by norm_num) μ
    have hint : Integrable fr μ := hcont.integrable_of_hasCompactSupport hfr_cs
    have hpos : 0 < ∫ g, fr g ∂μ := by
      have hnn : 0 ≤ fr := by
        intro g
        exact (hφr ⟨(g : OMA.S_mo_135747.G).val, rfl⟩).1
      rw [integral_pos_iff_support_of_nonneg hnn hint]
      exact hcont.isOpen_support.measure_pos μ ⟨1, by simp [fr, hφ1]⟩
    have hI : ∫ g, f g ∂μ ≠ 0 := by
      show ∫ g, ((fr g : ℝ) : ℂ) ∂μ ≠ 0
      rw [integral_complex_ofReal]
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    have e1 : OMA.S_mo_135747.character ρ0 μ f = ∫ g, f g ∂μ := by
      unfold OMA.S_mo_135747.character
      congr 1
      funext g
      simp [ρ0]
    have e2 : OMA.S_mo_135747.character π0 μ f = (∫ g, f g ∂μ) * 2 := by
      unfold OMA.S_mo_135747.character
      rw [← integral_mul_const]
      congr 1
      funext g
      simp [π0]
    have hC := h2.mp (h1.mp hFell) f hTest
    simp only [e1, e2] at hC
    have h3 := tendsto_const_nhds_iff.mp hC
    apply hI
    linear_combination -h3
  have hlc : LocallyCompactSpace OMA.S_mo_135747.G :=
    (Units.isOpenEmbedding_val (R := OMA.S_mo_135747.Ambient)).locallyCompactSpace
  exact key Measure.haar
