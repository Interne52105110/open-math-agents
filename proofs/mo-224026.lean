import OMAStatements.S_mo_224026
import Mathlib

/-!
Normalise the i-th coordinate: with c = (v i)⁻¹ where v i ≠ 0 and 1 elsewhere, take w = c • v and
u = (2 c) • v. Both are measurable eigenvectors for ev. The preimage of {1} under the i-th coordinate
of w is {v i ≠ 0}, of positive measure, while for u it is empty, so the laws differ.
-/

open Classical in
open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_224026.main := by
  intro Ω _ μ n A ev v i hv hev hμ
  have hvi : Measurable (fun ω => v ω i) := (measurable_pi_apply i).comp hv
  have hZ : MeasurableSet {ω | v ω i = 0} := hvi (measurableSet_singleton 0)
  let c : Ω → ℂ := fun ω => if v ω i = 0 then 1 else (v ω i)⁻¹
  have hc : Measurable c := Measurable.ite hZ measurable_const hvi.inv
  have hc0 : ∀ ω, c ω ≠ 0 := by
    intro ω
    by_cases h : v ω i = 0
    · have e : c ω = 1 := if_pos h
      rw [e]
      exact one_ne_zero
    · have e : c ω = (v ω i)⁻¹ := if_neg h
      rw [e]
      exact inv_ne_zero h
  have key : ∀ d : Ω → ℂ, Measurable d → (∀ ω, d ω ≠ 0) →
      Measurable (fun ω => d ω • v ω) ∧
        ∀ ω, d ω • v ω ≠ 0 ∧ (A ω).mulVec (d ω • v ω) = ev ω • (d ω • v ω) := by
    intro d hd hd0
    refine ⟨hd.smul hv, fun ω => ⟨smul_ne_zero (hd0 ω) (hev ω).1, ?_⟩⟩
    rw [Matrix.mulVec_smul, (hev ω).2, smul_comm]
  have h2c : Measurable (fun ω => 2 * c ω) := measurable_const.mul hc
  have h2c0 : ∀ ω, 2 * c ω ≠ 0 := fun ω => mul_ne_zero two_ne_zero (hc0 ω)
  obtain ⟨hu, hu'⟩ := key _ h2c h2c0
  obtain ⟨hw, hw'⟩ := key c hc hc0
  refine ⟨fun ω => (2 * c ω) • v ω, fun ω => c ω • v ω, hu, hw, hu', hw', ?_⟩
  intro h
  have e := congrArg (fun m : Measure ℂ => m {1}) h
  change Measure.map (fun ω => ((2 * c ω) • v ω) i) μ {1}
    = Measure.map (fun ω => (c ω • v ω) i) μ {1} at e
  have hui : Measurable (fun ω => ((2 * c ω) • v ω) i) := (measurable_pi_apply i).comp hu
  have hwi : Measurable (fun ω => (c ω • v ω) i) := (measurable_pi_apply i).comp hw
  have s1 : (fun ω => ((2 * c ω) • v ω) i) ⁻¹' {1} = ∅ := by
    ext ω
    show (2 * c ω) * v ω i = 1 ↔ False
    by_cases h : v ω i = 0
    · rw [h, mul_zero]
      exact iff_false_intro zero_ne_one
    · have e : c ω = (v ω i)⁻¹ := if_neg h
      rw [e, mul_assoc, inv_mul_cancel₀ h, mul_one]
      exact iff_false_intro (by norm_num)
  have s2 : (fun ω => (c ω • v ω) i) ⁻¹' {1} = {ω | v ω i ≠ 0} := by
    ext ω
    show c ω * v ω i = 1 ↔ v ω i ≠ 0
    by_cases h : v ω i = 0
    · rw [h, mul_zero]
      exact iff_of_false zero_ne_one (fun h' => h' rfl)
    · have e : c ω = (v ω i)⁻¹ := if_neg h
      rw [e, inv_mul_cancel₀ h]
      exact iff_of_true rfl h
  rw [Measure.map_apply hui (measurableSet_singleton 1),
    Measure.map_apply hwi (measurableSet_singleton 1), s1, s2, measure_empty] at e
  exact hμ e.symm
