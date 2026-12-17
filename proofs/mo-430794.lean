import OMAStatements.S_mo_430794
import Mathlib

/-!
Going down identifies the minimal primes with the primes over p.
Use transitivity and the correspondence with irreducible components.
-/

open OMA.S_mo_430794 PrimeSpectrum in
open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_430794.main := by
  intro A B G _ _ _ _ _ _ _ _ _ _ _ p _ P _ _ I
  have := Algebra.IsInvariant.isIntegral A B G
  have eq : I.minimalPrimes = MulAction.orbit G P := by
    rw [Algebra.IsInvariant.orbit_eq_primesOver A B G p P]
    ext Q
    constructor
    · intro h
      have hq : Q.IsPrime := h.1.1
      have le : p ≤ Q.under A := Ideal.map_le_iff_le_comap.mp h.1.2
      obtain ⟨R, hr, hp, ho⟩ := Ideal.exists_ideal_le_liesOver_of_le Q le
      have hl : I ≤ R := Ideal.map_le_iff_le_comap.mpr ho.over.le
      have e := le_antisymm hr (h.2 ⟨hp, hl⟩ hr)
      exact ⟨hq, e ▸ ho⟩
    · intro h
      have : Q.IsPrime := h.1
      change Q ∈ (p.map (algebraMap A B)).minimalPrimes
      rw [h.2.over]
      exact Ideal.IsIntegral.mem_minimalPrimes_map_under Q
  refine ⟨eq, ?_, ?_⟩
  · have card := Nat.card_congr (Ideal.minimalPrimes.equivIrreducibleComponents I).toEquiv
    rw [MulAction.index_stabilizer, ← eq, ← Nat.card_coe_set_eq]
    exact card.symm
  · intro Q _ R _
    rw [← zeroLocus_sup]
    exact ⟨rfl, zeroLocus_empty_iff_eq_top⟩
