import OMAStatements.S_mo_440960
import Mathlib

/-!
Integrate conditional expectations over measurable sets for the marginals. Conditioning the product with the first indicator gives a symmetric integral of two conditional expectations.
-/

open OMA.S_mo_440960 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_440960.main := by
  intro X m m₀ μ _ hm A B hA hB
  let I := fun S : Set X => S.indicator (fun _ => (1 : ℝ))
  have hi (S : Set X) (hS : MeasurableSet S) : Integrable (I S) μ :=
    (integrable_const _).indicator hS
  have rect (S T : Set X) (hs : MeasurableSet S) (ht : MeasurableSet T) :
      condCouplingRect m μ S T = ∫ x, (μ[I S | m] * μ[I T | m]) x ∂μ := by
    have he : I S * μ[I T | m] = S.indicator (μ[I T | m]) := by
      funext x
      by_cases hx : x ∈ S <;> simp [I, hx]
    have hp : Integrable (I S * μ[I T | m]) μ := he.symm ▸ integrable_condExp.indicator hs
    rw [← integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
      stronglyMeasurable_condExp hp (hi S hs)), integral_condExp hm, he, integral_indicator hs]
    rfl
  unfold condCouplingRect
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.indicator_univ, condExp_const hm]
    simp [Measure.real]
  · rw [setIntegral_univ, integral_condExp hm, integral_indicator hB]
    simp [Measure.real]
  · intro hs
    rw [setIntegral_condExp hm (hi B hB) hs, setIntegral_indicator hB]
    simp [Measure.real, Set.inter_comm]
  · exact (rect A B hA hB).trans (by rw [mul_comm]; exact (rect B A hB hA).symm)
