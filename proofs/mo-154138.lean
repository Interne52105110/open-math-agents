import OMAStatements.S_mo_154138
import Mathlib

/-!
A zero dimensional domain is a field. Jacobson finiteness makes it
module finite over the integers, and the contracted zero ideal gives
a finite residue field over which the module is still finite.
-/

open OMA.S_mo_154138 in
theorem OMA.solution : type_of% @OMA.S_mo_154138.main := by
  refine ⟨?_, ?_, inferInstance, inferInstance,
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField⟩
  · intro R K _ _ _ _ _ _
    constructor
    · intro h
      have := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr h
      let _ : Field R := (Ring.KrullDimLE.isField_of_isDomain (R := R)).toField
      have : IsJacobsonRing ℤ := by
        apply isJacobsonRing_iff_prime_eq.mpr
        intro P hp
        by_cases hP : P = ⊥
        · subst P
          apply eq_bot_iff.mpr
          intro x hx
          obtain ⟨z,hz⟩ := Ideal.mem_jacobson_iff.mp hx 3
          rw [Ideal.mem_bot] at hz ⊢
          have hu : IsUnit (3*x+1) := by
            exact ⟨⟨3*x+1,z,by linarith,by linarith⟩,rfl⟩
          rcases Int.isUnit_iff.mp hu with h | h <;> omega
        · have := Ring.HasFiniteQuotients.maximalOfPrime hP
          exact Ideal.jacobson_eq_self_of_isMaximal
      have := finite_of_finite_type_of_isJacobsonRing ℤ R
      let I : Ideal R := ⊥
      let J := Ideal.under ℤ I
      have hj : J ≠ ⊥ := by
        have hm : J.IsMaximal := by
          change (Ideal.comap (algebraMap ℤ R) ⊥).IsMaximal
          rw [← RingHom.ker_eq_comap_bot]
          exact Algebra.ker_algebraMap_isMaximal_of_isIntegral ℤ R
        exact Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField
      have : Finite (ℤ ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hj
      have : Module.Finite (ℤ ⧸ J) (R ⧸ I) := Module.Finite.of_restrictScalars_finite ℤ _ _
      have : Finite (R ⧸ I) := Module.finite_of_finite (ℤ ⧸ J)
      have : Finite R := Finite.of_surjective _ (RingEquiv.quotientBot R).surjective
      apply Finite.of_surjective (algebraMap R K)
      intro x
      obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
      exact ⟨a / b, map_div₀ _ _ _⟩
    · intro h
      have : Finite R := Finite.of_injective _ (IsFractionRing.injective R K)
      exact ringKrullDim_eq_zero_of_isField (Finite.isField_of_domain R)
  · intro K _ h
    exact ⟨inferInstance, inferInstance, ringKrullDim_eq_zero_of_field K⟩
