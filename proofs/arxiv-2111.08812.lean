import OMAStatements.S_arxiv_2111_08812
import Mathlib

/-!
Termwise Pascal rule: with `2 ^ (n + 1) = N + 1`, for every integer `k`,
`C(N, k) + C(N, k - 1) = C(N + 1, k)` (both sides vanish for `k < 0`, and for `k = 0` they are
`1`).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_08812.main := by
  intro n l d
  unfold OMA.S_arxiv_2111_08812.predictedRank
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_mul]
  congr 1
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ (n + 1) = N + 1 :=
    ⟨2 ^ (n + 1) - 1, by have := Nat.one_le_two_pow (n := n + 1); omega⟩
  rw [hN]
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  unfold OMA.S_arxiv_2111_08812.chooseInt
  by_cases h0 : (0 : ℤ) ≤ (d : ℤ) - 2 * (i : ℤ)
  · by_cases h1 : (0 : ℤ) ≤ (d : ℤ) - 1 - 2 * (i : ℤ)
    · simp only [if_pos h0, if_pos h1]
      obtain ⟨m, hm⟩ : ∃ m : ℕ, ((d : ℤ) - 1 - 2 * (i : ℤ)).toNat = m := ⟨_, rfl⟩
      have e1 : ((d : ℤ) - 2 * (i : ℤ)).toNat = m + 1 := by omega
      rw [e1, hm, Nat.choose_succ_succ]
      exact add_comm _ _
    · have h2 : (d : ℤ) - 2 * (i : ℤ) = 0 := by omega
      simp only [if_pos h0, if_neg h1]
      rw [h2]
      simp
  · have h1 : ¬ (0 : ℤ) ≤ (d : ℤ) - 1 - 2 * (i : ℤ) := by omega
    rw [if_neg h0, if_neg h1, if_neg h0]
