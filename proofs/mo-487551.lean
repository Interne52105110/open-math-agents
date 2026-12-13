import OMAStatements.S_mo_487551
import Mathlib

/-!
Normalized trace fixes the embedded base field. This gives a projection
onto that field, and normalization preserves the trace kernel.
-/

open OMA.S_mo_487551 in
theorem OMA.solution : type_of% @OMA.S_mo_487551.main := by
  intro K L _ _ _ _ h
  have hp : LinearMap.IsProj (LinearMap.range (Algebra.linearMap K L)) (traceProj K L) := by
    constructor
    · intro x
      exact ⟨(Module.finrank K L : K)⁻¹ * Algebra.trace K L x, rfl⟩
    · rintro _ ⟨a, rfl⟩
      change algebraMap K L ((Module.finrank K L : K)⁻¹ *
        Algebra.trace K L (algebraMap K L a)) = algebraMap K L a
      rw [Algebra.trace_algebraMap, nsmul_eq_mul, inv_mul_cancel_left₀ h]
  have hk : LinearMap.ker (traceProj K L) = LinearMap.ker (Algebra.trace K L) := by
    ext x
    change algebraMap K L ((Module.finrank K L : K)⁻¹ * Algebra.trace K L x) = 0 ↔
      Algebra.trace K L x = 0
    rw [map_eq_zero_iff _ (algebraMap K L).injective, mul_eq_zero]
    simp [h]
  refine ⟨?_, le_antisymm ?_ ?_, hk, hk ▸ hp.isCompl⟩
  · exact LinearMap.ext (fun x => hp.map_id _ (hp.map_mem x))
  · rintro _ ⟨x, rfl⟩
    exact hp.map_mem x
  · exact fun x hx => ⟨x, hp.map_id x hx⟩
