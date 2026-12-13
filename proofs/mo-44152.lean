import OMAStatements.S_mo_44152
import Mathlib

/-!
Expand successor factorials for the recurrence. For each positive index
cancel the factorial and combine the powers into a single ratio.
-/

open OMA.S_mo_44152 in
theorem OMA.solution : type_of% @OMA.S_mo_44152.main := by
  intro K _ _ q q' hq
  refine ⟨by simp [derivCoeff], ?_, ?_⟩
  · rintro (_ | n) hn
    · omega
    rw [derivCoeff, derivCoeff, Nat.factorial_succ, Nat.cast_mul,
      pow_succ (-1 : K), pow_succ q (n + 1), mul_inv_rev]
    ring
  · intro N
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hp := (Finset.mem_Icc.mp hi).1
    obtain _ | n := i
    · omega
    have hf : (n.factorial : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have hn : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have he : 1 - q' * q⁻¹ = (-1) * (q' - q) * q⁻¹ := by
      field_simp
      ring
    rw [derivCoeff, Nat.factorial_succ, Nat.cast_mul, he, mul_pow, mul_pow,
      inv_pow, pow_succ (-1 : K)]
    field_simp
