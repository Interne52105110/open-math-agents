import OMAStatements.S_mo_257791
import Mathlib

/-!
Use the fraction field of the integers. Multiplication identifies its tensor square with itself and both local rings are rational. Finiteness would force the integers to be a field.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257791.main) := by
  intro h
  have inj := FaithfulSMul.algebraMap_injective ℤ ℚ
  have fin : Module.Finite ℤ ℚ := by
    apply h ℤ ℚ
    · have : TensorProduct.CompatibleSMul ℤ ℚ ℚ ℚ :=
        IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors ℤ) ..
      exact (Algebra.TensorProduct.lmulEquiv ℤ ℚ).bijective
    · intro P _
      have hP := P.eq_bot_of_prime
      have hQ : P.comap (algebraMap ℤ ℚ) = ⊥ := by
        rw [hP, Ideal.comap_bot_of_injective _ inj]
      have : IsLocalization (P.comap (algebraMap ℤ ℚ)).primeCompl ℚ := by
        have eq : (P.comap (algebraMap ℤ ℚ)).primeCompl = nonZeroDivisors ℤ := by
          ext x
          rw [Ideal.mem_primeCompl_iff, hQ, ← Ideal.primeCompl_bot, Ideal.mem_primeCompl_iff]
        rw [eq]
        exact (inferInstance : IsFractionRing ℤ ℚ)
      have : IsLocalization P.primeCompl ℚ := by
        apply IsLocalization.self
        intro x hx
        exact isUnit_iff_ne_zero.mpr fun he => hx (he.symm ▸ P.zero_mem)
      exact ⟨(Localization.algEquiv (P.comap (algebraMap ℤ ℚ)).primeCompl ℚ).trans
        ((Localization.algEquiv P.primeCompl ℚ).symm.restrictScalars ℤ)⟩
  exact Int.not_isField (isField_of_isIntegral_of_isField inj (Field.toIsField ℚ))
