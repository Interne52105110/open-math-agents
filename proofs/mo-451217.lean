import OMAStatements.S_mo_451217
import Mathlib

/-!
Independence gives the product law. Identify its density on measurable
rectangles by finite Fubini, then evaluate on the partial sum inequalities.
-/

open OMA.S_mo_451217 in
open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_451217.main := by
  intro Ω _ μ n γ hγ X hX hi hl a
  let f := cauchyPDFReal 0 γ
  have hf : Integrable f := integrable_cauchyPDFReal 0
  have hp (x : ℝ) : 0 ≤ f x := (cauchyPDF_pos 0 hγ.ne' x).le
  let g := fun x : Fin (n + 1) → ℝ => ∏ i, f (x i)
  have hg : Integrable g := Integrable.fintype_prod
    (μ := fun _ : Fin (n + 1) => volume) (f := fun _ => f) (fun _ => hf)
  have hn (x) : 0 ≤ g x := Finset.prod_nonneg fun i _ => hp (x i)
  have hd : Measure.pi (fun _ : Fin (n + 1) => cauchyMeasure 0 γ) =
      volume.withDensity (fun x => ENNReal.ofReal (g x)) := by
    apply Measure.pi_eq
    intro s hs
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← ofReal_integral_eq_lintegral_ofReal hg.restrict (ae_of_all _ hn),
      volume_pi, Measure.restrict_pi_pi]
    unfold g
    rw [integral_fintype_prod_eq_prod (E := fun _ : Fin (n + 1) => ℝ) (fun _ => f),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg hp)]
    apply Finset.prod_congr rfl
    intro i _
    rw [cauchyMeasure_of_scale_ne_zero 0 hγ.ne', withDensity_apply _ (hs i),
      ofReal_integral_eq_lintegral_ofReal hf.restrict (ae_of_all _ hp)]
    rfl
  have hb : MeasurableSet (below (m := n + 1) a) := by
    unfold below
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le
      (by unfold partialSum; fun_prop) measurable_const
  have he : {ω | runningMax (fun i => X i ω) ≤ a} =
      (fun ω i => X i ω) ⁻¹' below (m := n + 1) a := by
    ext ω
    simp [runningMax, Finset.sup'_le_iff, below]
  have hm := hi.map_fun_eq_pi_map (fun i => (hX i).aemeasurable)
  simp_rw [hl] at hm
  rw [he, Measure.real, ← Measure.map_apply (measurable_pi_lambda _ hX) hb,
    hm, hd, withDensity_apply _ hb]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn)
    hg.restrict.aestronglyMeasurable).symm
