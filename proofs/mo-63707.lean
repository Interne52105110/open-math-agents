import OMAStatements.S_mo_63707
import Mathlib

/-!
Bound the two truncated factors separately. The remaining claims follow by arithmetic.
-/

open OMA.S_mo_63707 in
theorem OMA.solution : type_of% @OMA.S_mo_63707.main := by
  intro d g P H f h hg hp hP hH hf hh
  refine ⟨⟨hp, ?_⟩, ?_, ?_⟩
  · intro j hj
    by_contra! hlt
    have := (hP j hj).trans (Nat.mul_le_mul (show j-1 ≤ d+2 by omega)
      (show j-2 ≤ d+1 by omega))
    nlinarith
  · intro j hj
    obtain ⟨k, hk, hk'⟩ := hH j hj
    nlinarith
  · intro m hm
    have h1 := hf m hm
    have h2 := hh m hm
    have h3 := hf (m+1) (by omega)
    rw [Nat.add_mul, one_mul] at h3
    omega
