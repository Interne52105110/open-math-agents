import OMAStatements.S_mo_219104
import Mathlib

/-!
Conjugation preserves trace. Apply the product and tensor trace identities.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219104.main := by
  intro G k V W _ _ _ _ _ _ _ _ ρ σ
  unfold OMA.S_mo_219104.repChar
  refine ⟨?_, fun g => LinearMap.trace_prodMap' _ _, fun g => LinearMap.trace_tensorProduct' _ _⟩
  intro g h
  rw [map_mul, map_mul, map_inv]
  exact LinearMap.trace_conj' (ρ g).toLinearMap (ρ h)
