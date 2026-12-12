import OMAStatements.S_mo_296699
import Mathlib

/-!
The norm criterion for units reduces to coprimality of the primes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_296699.main := by
  intro p ℓ h hp hn
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes h.out hp).mpr hn.symm
