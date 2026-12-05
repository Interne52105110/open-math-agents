import OMAStatements.S_mo_391223
import Mathlib

/-!
Counterexample p = 3, D = 1, g = 8, n = 1: here A = 2, plog 3 8 1 = -16760835/8,
plog 3 2 1 = -195/8, so dlog - 1 = -85952/85953 = -85952/(3 * 28651), whose 3-adic
norm is 3 > 1 = padicNorm 3 (3 ^ 0).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391223.main) := by
  intro h
  have hg : OMA.S_mo_391223.plog 3 8 1 ≠ 0 := by
    norm_num [OMA.S_mo_391223.plog, OMA.S_mo_391223.plogSum, Finset.sum_range_succ]
  have h1 := h 3 Nat.prime_three 1 8 1 one_pos (by norm_num) one_pos (by norm_num) hg
  have hA : (8 ^ 1) % 3 ^ 1 = 2 := by norm_num
  rw [hA] at h1
  have hd : OMA.S_mo_391223.dlog 3 8 2 1 - ((1 : ℕ) : ℚ)
      = -(((85952 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) * ((28651 : ℕ) : ℚ))) := by
    norm_num [OMA.S_mo_391223.dlog, OMA.S_mo_391223.plog, OMA.S_mo_391223.plogSum,
      Finset.sum_range_succ]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have e1 : padicNorm 3 ((85952 : ℕ) : ℚ) = 1 := (padicNorm.nat_eq_one_iff _).2 (by norm_num)
  have e2 : padicNorm 3 ((28651 : ℕ) : ℚ) = 1 := (padicNorm.nat_eq_one_iff _).2 (by norm_num)
  rw [hd, padicNorm.neg, padicNorm.div, padicNorm.mul, padicNorm.padicNorm_p_of_prime, e1, e2]
    at h1
  norm_num at h1
