import OMAStatements.S_mo_450169
import Mathlib

/-!
The implication is false. Take the process constantly 0 under the Dirac measure at 0, all the
transition kernels equal to the identity kernel, both generators equal to 0 and target 1.
Every hypothesis holds (the identity kernel leaves every Dirac measure invariant), but the
constant path 0 does not converge to 1.
-/

open MeasureTheory in
open ProbabilityTheory in
open Filter in
open scoped Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450169.main) := by
  intro h
  have hTF : OMA.S_mo_450169.IsTransitionFamily (fun _ _ : ℝ => (Kernel.id : Kernel ℝ ℝ)) :=
    ⟨fun _ _ _ => inferInstance, fun _ => rfl, fun _ _ _ _ _ => Kernel.id_comp _⟩
  have hG : OMA.S_mo_450169.HasGenerator (fun _ _ : ℝ => (Kernel.id : Kernel ℝ ℝ))
      (fun _ _ _ => 0) := by
    intro t _ f _ x
    refine Tendsto.congr (fun h' => ?_) tendsto_const_nhds
    simp [Kernel.id_apply]
  have hcond : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ f : BoundedContinuousFunction ℝ ℝ,
      (Measure.dirac (0 : ℝ))[fun _ : ℝ => f 0 |
        (Filtration.const ℝ (inferInstance : MeasurableSpace ℝ) le_rfl) s]
        =ᵐ[Measure.dirac (0 : ℝ)]
      fun _ : ℝ => ∫ y, f y ∂((Kernel.id : Kernel ℝ ℝ) (0 : ℝ)) := by
    intro s t _ _ f
    have e1 : (fun _ : ℝ => ∫ y, f y ∂((Kernel.id : Kernel ℝ ℝ) (0 : ℝ))) = fun _ => f 0 := by
      funext ω
      rw [Kernel.id_apply, integral_dirac]
    have e2 : (Measure.dirac (0 : ℝ))[fun _ : ℝ => f 0 |
        (Filtration.const ℝ (inferInstance : MeasurableSpace ℝ) le_rfl) s] = fun _ => f 0 :=
      condExp_const ((Filtration.const ℝ (inferInstance : MeasurableSpace ℝ) le_rfl).le s) (f 0)
    exact Filter.EventuallyEq.of_eq (e2.trans e1.symm)
  have hc := h (Measure.dirac (0 : ℝ))
    (Filtration.const ℝ (inferInstance : MeasurableSpace ℝ) le_rfl)
    (fun _ _ => 0) (fun _ _ => Kernel.id) (fun _ => Kernel.id) (fun _ _ _ => 0) (fun _ _ => 0) 1
    hTF hTF (fun _ => measurable_const) (ae_of_all _ (fun _ => continuous_const)) hcond hG hG
    (fun _ _ _ => tendsto_const_nhds)
    (fun _ _ => (Measure.dirac_bind (Kernel.measurable _) 1).trans (Kernel.id_apply 1))
  obtain ⟨ω, hω⟩ := hc.exists
  exact absurd (tendsto_nhds_unique hω tendsto_const_nhds) one_ne_zero
