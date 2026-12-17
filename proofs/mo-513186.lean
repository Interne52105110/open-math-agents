import OMAStatements.S_mo_513186
import Mathlib

/-!
Use the unique center to fix a chart. Its exponent k fails the test modulo two to the power k+1.
-/

open OMA.S_mo_513186 in
theorem OMA.solution : type_of% @OMA.S_mo_513186.main := by
  have ht (n : Nat) : emptyAfterInvertingTwo (test n) := by
    exact ⟨n+1, by simp [test]⟩
  refine ⟨ht, ?_⟩
  intro Center Chart inside eq cover empty unique h
  obtain ⟨p, _⟩ := h 0 (ht 0)
  obtain ⟨i, hi⟩ := cover p
  obtain ⟨k, hk⟩ := empty i
  obtain ⟨q, hq⟩ := h k (ht k)
  have H := hq i (unique p q ▸ hi) _ _ hk
  have hp : 0 < 2^k := by positivity
  have hl : 2^k < 2^(k+1) := by rw [pow_succ]; omega
  simp [test, Nat.mod_eq_of_lt hl] at H
