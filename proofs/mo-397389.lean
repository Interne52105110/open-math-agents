import OMAStatements.S_mo_397389
import Mathlib

/-!
Summing coordinates kills every column of the differential.
A coordinate vector has sum one and thus survives in the quotient.
-/

open OMA.S_mo_397389 in
theorem OMA.solution : type_of% @OMA.S_mo_397389.main := by
  intro m
  let L : (Fin (m + 1) → ℤ) →ₗ[ℤ] ℤ := ∑ i, LinearMap.proj i
  have hl (i : Fin (m + 1)) : L (Pi.single i 1) = 1 := by
    simp [L, LinearMap.sum_apply, Pi.single_apply]
  have hz (a : OmittedPair m → ℤ) : L (topDifferential m a) = 0 := by
    change L (∑ p : OmittedPair m, a p • (Pi.single p.1.1 1 - Pi.single p.1.2 1)) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun p _ => by rw [map_smul, map_sub, hl, hl, sub_self, smul_zero]
  refine ⟨Submodule.Quotient.mk (Pi.single (0 : Fin (m + 1)) (1 : ℤ)), 0, ?_⟩
  intro h
  obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range (topDifferential m))).mp h
  exact one_ne_zero ((hl 0).symm.trans ((congrArg L ha).symm.trans (hz a)))
