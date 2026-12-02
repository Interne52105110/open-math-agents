import OMAStatements.S_arxiv_1807_05121
import Mathlib

/-!
Both identities follow from the two binomial recurrences
`C(k, i+1) (i+1) i = k (k-1) C(k-2, i-1)` and
`C(k-2, i-1) (k-i-1) (k-i-2) = (k-2) (k-3) C(k-4, i-1)`, after clearing the nonzero denominators.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05121.main := by
  have key : ∀ (K I A B D : ℚ), 1 ≤ I → I + 3 ≤ K →
      A * (I + 1) * I = K * (K - 1) * B →
      B * (K - I - 1) * (K - I - 2) = (K - 2) * (K - 3) * D →
      I * (K - 2 - I) / (K - 1) * A = K / (I + 1) * (K - 2 - I) * B ∧
      (K - 2) * (K - 3) / (6 * (I + 1) * (K - I - 1)) * D ^ 2 =
        1 / (6 * K) * (K / (I + 1) * (K - 2 - I) * B) * D := by
    intro K I A B D hI hK hAB hBD
    have d1 : K - 1 ≠ 0 := (by linarith : (0 : ℚ) < K - 1).ne'
    have d2 : I + 1 ≠ 0 := (by linarith : (0 : ℚ) < I + 1).ne'
    have d4 : K - I - 1 ≠ 0 := (by linarith : (0 : ℚ) < K - I - 1).ne'
    have d6 : K ≠ 0 := (by linarith : (0 : ℚ) < K).ne'
    have e1 : I * (K - 2 - I) * A / (K - 1) = K * (K - 2 - I) * B / (I + 1) := by
      rw [div_eq_div_iff d1 d2]
      linear_combination (K - 2 - I) * hAB
    have l1 : I * (K - 2 - I) / (K - 1) * A = I * (K - 2 - I) * A / (K - 1) := by ring
    have r1 : K / (I + 1) * (K - 2 - I) * B = K * (K - 2 - I) * B / (I + 1) := by ring
    have e2 : (K - 2) * (K - 3) * D ^ 2 / (6 * (I + 1) * (K - I - 1)) =
        K * ((K - 2 - I) * B * D) / (6 * K) / (I + 1) := by
      rw [div_div, div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num : (6 : ℚ) ≠ 0) d2) d4)
        (mul_ne_zero (mul_ne_zero (by norm_num : (6 : ℚ) ≠ 0) d6) d2)]
      linear_combination (-(6 * K * (I + 1) * D)) * hBD
    have l2 : (K - 2) * (K - 3) / (6 * (I + 1) * (K - I - 1)) * D ^ 2 =
        (K - 2) * (K - 3) * D ^ 2 / (6 * (I + 1) * (K - I - 1)) := by ring
    have r2 : 1 / (6 * K) * (K / (I + 1) * (K - 2 - I) * B) * D =
        K * ((K - 2 - I) * B * D) / (6 * K) / (I + 1) := by ring
    exact ⟨l1.trans (e1.trans r1.symm), l2.trans (e2.trans r2.symm)⟩
  intro k i hi hk
  have hI : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi
  have hK : (i : ℚ) + 3 ≤ (k : ℚ) := by exact_mod_cast hk
  have hAB : (k.choose (i + 1) : ℚ) * ((i : ℚ) + 1) * (i : ℚ) =
      (k : ℚ) * ((k : ℚ) - 1) * ((k - 2).choose (i - 1) : ℚ) := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = j + m + 4 := ⟨k - j - 4, by omega⟩
    rw [show j + m + 4 - 2 = j + m + 2 by omega, show j + 1 - 1 = j by omega]
    have hI' : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by norm_num
    have hK' : ((j + m + 4 : ℕ) : ℚ) = (j : ℚ) + m + 4 := by norm_num
    rw [hI', hK']
    have q1 : ((j : ℚ) + m + 4) * ((j + m + 3).choose (j + 1) : ℚ) =
        ((j + m + 4).choose (j + 1 + 1) : ℚ) * ((j : ℚ) + 2) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (j + m + 3) (j + 1)
    have q2 : ((j : ℚ) + m + 3) * ((j + m + 2).choose j : ℚ) =
        ((j + m + 3).choose (j + 1) : ℚ) * ((j : ℚ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (j + m + 2) j
    linear_combination (-((j : ℚ) + 1)) * q1 - ((j : ℚ) + m + 4) * q2
  have hBD : ((k - 2).choose (i - 1) : ℚ) * ((k : ℚ) - i - 1) * ((k : ℚ) - i - 2) =
      ((k : ℚ) - 2) * ((k : ℚ) - 3) * ((k - 4).choose (i - 1) : ℚ) := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = j + m + 4 := ⟨k - j - 4, by omega⟩
    rw [show j + m + 4 - 2 = j + m + 2 by omega, show j + m + 4 - 4 = j + m by omega,
      show j + 1 - 1 = j by omega]
    have hI' : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by norm_num
    have hK' : ((j + m + 4 : ℕ) : ℚ) = (j : ℚ) + m + 4 := by norm_num
    rw [hI', hK']
    have n3 : (j + m).choose j * (j + m + 1) = (j + m + 1).choose j * (m + 1) := by
      have h := Nat.choose_mul_succ_eq (j + m) j
      rwa [show j + m + 1 - j = m + 1 by omega] at h
    have n4 : (j + m + 1).choose j * (j + m + 2) = (j + m + 2).choose j * (m + 2) := by
      have h := Nat.choose_mul_succ_eq (j + m + 1) j
      rwa [show j + m + 1 + 1 - j = m + 2 by omega] at h
    have q3 : ((j + m).choose j : ℚ) * ((j : ℚ) + m + 1) =
        ((j + m + 1).choose j : ℚ) * ((m : ℚ) + 1) := by
      exact_mod_cast n3
    have q4 : ((j + m + 1).choose j : ℚ) * ((j : ℚ) + m + 2) =
        ((j + m + 2).choose j : ℚ) * ((m : ℚ) + 2) := by
      exact_mod_cast n4
    linear_combination (-((m : ℚ) + 1)) * q4 - ((j : ℚ) + m + 2) * q3
  unfold OMA.S_arxiv_1807_05121.betaSchreyer OMA.S_arxiv_1807_05121.rankN
    OMA.S_arxiv_1807_05121.coeffA
  exact key k i _ _ _ hI hK hAB hBD
