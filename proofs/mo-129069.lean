import OMAStatements.S_mo_129069
import Mathlib

/-!
Take the kernel `condDistrib Y id μ`, where `id : (Ω, m₀) → (Ω, m)`. It is a Markov kernel,
its mean is the conditional expectation given `m.comap id = m`, and the set-integral identity
is `setLIntegral_condDistrib_of_measurableSet`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_129069.main := by
  intro Ω m₀ μ _ m hm Y hY
  have hX : @Measurable Ω Ω m₀ m id := measurable_id'' hm
  have hYm : AEMeasurable Y μ := hY.1.aemeasurable
  refine ⟨@ProbabilityTheory.condDistrib Ω Ω ℝ _ _ _ m₀ m Y id μ _,inferInstance, ?_, ?_⟩
  · have h := ProbabilityTheory.condExp_ae_eq_integral_condDistrib' (mβ := m) (X := id)
      (μ := μ) hX hY
    rw [MeasurableSpace.comap_id] at h
    exact h
  · intro A B hA hB
    have hA' : @MeasurableSet Ω (m.comap id) A := ⟨A, hA, rfl⟩
    exact ProbabilityTheory.setLIntegral_condDistrib_of_measurableSet (mβ := m) (X := id)
      (μ := μ) hX hYm hB hA'
