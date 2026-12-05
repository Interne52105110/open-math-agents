import OMAStatements.S_mo_199108
import Mathlib

/-!
The statement is false. Take `n = N = 1` and `M = 0`. For every `k > 0` and `t > 0` the upper
tail sum for the parameters `k, k, 0` is zero: the term `i = 0` fails the test `0 ≥ 0 + t`, and
for `i ≥ 1` the binomial coefficient `choose 0 i` vanishes. So `f k k 0 t ≤ 0`, and this value
cannot exceed `1 / 2 - 1 / 4`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199108.main) := by
  rintro ⟨f, h1, h2⟩
  obtain ⟨k, hk, t, ht, hlt⟩ := h2 1 1 0 one_pos le_rfl (Nat.zero_le 1) (1 / 4) (by norm_num)
  have hup := (h1 (k * 1) (k * 1) (k * 0) (by omega) le_rfl (by omega) t ht).1
  have hzero : OMA.S_mo_199108.upper (k * 1) (k * 1) (k * 0) t = 0 := by
    unfold OMA.S_mo_199108.upper
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · have h' : t ≤ 0 := by simpa using h
        linarith
      · have hc : (k * 0).choose i = 0 := by
          rw [Nat.mul_zero]
          exact Nat.choose_eq_zero_of_lt hi
        rw [hc]
        simp
    · rfl
  rw [hzero] at hup
  linarith
