import OMAStatements.S_mo_99143
import Mathlib

/-!
Both parts are in Mathlib: `Module.mem_support_mono` and, for finite modules,
`Module.support_eq_zeroLocus`; a zero locus is closed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_99143.main := by
  refine ⟨fun R M _ _ _ p q h hp => Module.mem_support_mono h hp, fun R M _ _ _ _ => ?_⟩
  refine ⟨Module.support_eq_zeroLocus, ?_⟩
  rw [Module.support_eq_zeroLocus]
  exact PrimeSpectrum.isClosed_zeroLocus _
