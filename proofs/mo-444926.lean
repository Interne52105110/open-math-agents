import OMAStatements.S_mo_444926
import Mathlib

/-!
If q^2 differs from n^2 then alpha equals (m^2 - p^2)/(q^2 - n^2), a rational number, which
contradicts irrationality. Hence n^2 = q^2, so n = q, and then m^2 = p^2, so m = p.
-/

theorem OMA.solution : type_of% @OMA.S_mo_444926.main := by
  intro alpha ha m n p q h
  have key : ((q : ℝ) ^ 2 - (n : ℝ) ^ 2) = 0 := by
    by_contra hne
    refine ha ⟨((m : ℚ) ^ 2 - (p : ℚ) ^ 2) / ((q : ℚ) ^ 2 - (n : ℚ) ^ 2), ?_⟩
    push_cast
    rw [div_eq_iff hne]
    linear_combination h
  have hnq' : (n : ℝ) ^ 2 = (q : ℝ) ^ 2 := by linarith
  have hmp' : (m : ℝ) ^ 2 = (p : ℝ) ^ 2 := by
    rw [hnq'] at h
    linarith
  have hnq : n ^ 2 = q ^ 2 := by exact_mod_cast hnq'
  have hmp : m ^ 2 = p ^ 2 := by exact_mod_cast hmp'
  exact ⟨(Nat.pow_left_inj two_ne_zero).mp hmp, (Nat.pow_left_inj two_ne_zero).mp hnq⟩
