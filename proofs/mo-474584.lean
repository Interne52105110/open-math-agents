import OMAStatements.S_mo_474584
import Mathlib

/-!
Finrank is multiplicative even with the zero convention for infinite rank. No natural cube is two.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474584.main) := by
  rintro ⟨V, _, _, ⟨e⟩⟩
  have h := e.finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_prod,
    Module.finrank_self] at h
  set n := Module.finrank ℚ V
  by_cases hn : n ≤ 1
  · interval_cases n <;> norm_num at h
  · have h2 : 2 ≤ n := by omega
    have h8 := Nat.mul_le_mul (Nat.mul_le_mul h2 h2) h2
    omega
