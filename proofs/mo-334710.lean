import OMAStatements.S_mo_334710
import Mathlib

/-!
Use integral closedness of the integers for the forward direction.
For the converse, evaluate the given monic lift at the element.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334710.main := by
  intro K _ _ θ
  have he (h : IsIntegral ℤ θ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h
  refine ⟨fun h => ⟨?_, minpoly.monic h, he h⟩, ?_⟩
  · rw [he h]
    exact (minpoly.monic h).map _
  · constructor
    · intro h
      exact ⟨_, minpoly.monic h, (he h).symm⟩
    · rintro ⟨f, hf, heq⟩
      refine ⟨f, hf, ?_⟩
      change Polynomial.aeval θ f = 0
      rw [← Polynomial.aeval_map_algebraMap ℚ, heq, minpoly.aeval]
