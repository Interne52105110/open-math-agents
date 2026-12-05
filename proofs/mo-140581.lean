import OMAStatements.S_mo_140581
import Mathlib

/-!
The line L = {p | p.2 = 1} is Lebesgue-null (it is univ ×ˢ {1}), but conv L is at least
seg0 {q | q.2 = 0} * seg1 {q | q.2 = 1} = 1 * 1, because a point of the first segment plus a
point of the second segment always lies on L. Hence conv is not absolutely continuous.
-/

open MeasureTheory OMA.S_mo_140581 in
theorem OMA.solution : type_of% @OMA.S_mo_140581.main := by
  intro h
  have hLm : MeasurableSet {p : ℝ × ℝ | p.2 = 1} :=
    (isClosed_eq continuous_snd continuous_const).measurableSet
  have hvol : volume {p : ℝ × ℝ | p.2 = 1} = 0 := by
    have e : {p : ℝ × ℝ | p.2 = 1} = Set.univ ×ˢ {1} := by
      ext p
      simp
    rw [e, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hc := h hvol
  unfold conv at hc
  rw [Measure.map_apply (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2) (by fun_prop) hLm] at hc
  have hsub : ({q : ℝ × ℝ | q.2 = 0} ×ˢ {q : ℝ × ℝ | q.2 = 1}) ⊆
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2) ⁻¹' {p : ℝ × ℝ | p.2 = 1} := by
    intro x hx
    simp only [Set.mem_prod, Set.mem_ofPred_eq] at hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.snd_add, hx.1, hx.2, zero_add]
  have h0 : seg0 {q : ℝ × ℝ | q.2 = 0} = 1 := by
    unfold seg0
    rw [Measure.map_apply (by fun_prop) (isClosed_eq continuous_snd continuous_const).measurableSet]
    have e : (fun s : ℝ => (s, (0 : ℝ))) ⁻¹' {q : ℝ × ℝ | q.2 = 0} = Set.univ := by
      ext
      simp
    rw [e, Measure.restrict_apply_univ, Real.volume_Icc]
    simp
  have h1 : seg1 {q : ℝ × ℝ | q.2 = 1} = 1 := by
    unfold seg1
    rw [Measure.map_apply (by fun_prop) hLm]
    have e : (fun s : ℝ => (s, (1 : ℝ))) ⁻¹' {q : ℝ × ℝ | q.2 = 1} = Set.univ := by
      ext
      simp
    rw [e, Measure.restrict_apply_univ, Real.volume_Icc]
    simp
  have : SFinite seg1 := by
    unfold seg1
    infer_instance
  have h2 := (measure_mono (μ := seg0.prod seg1) hsub).trans_eq hc
  rw [Measure.prod_prod, h0, h1, one_mul] at h2
  exact absurd h2 (by norm_num)
