import OMAStatements.S_arxiv_2501_12865
import Mathlib

/-!
Each `N i` satisfies `N i ≤ P i ≤ S^(-p/2) (N i)^(p/2)`, hence `S^(p/2) ≤ (N i)^(p/2 - 1)` and, taking
the power `2 / (p - 2)`, `S^(p/(p-2)) ≤ N i`; summing gives the first inequality. The second follows
from `(4 - p) ∑ P ≤ 2 ∑ N`. Summing the Nehari identities gives `∑ N + b (∑ D)² = ∑ P`, which makes
the third an equality.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_12865.main := by
  intro k p b S hp hp4 hb hS N D P hN hD hne hneg hsob
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hp0 : 0 < p := by linarith
  have hDs : 0 ≤ ∑ j, D j := Finset.sum_nonneg fun j _ => hD j
  have hNi : ∀ i, S ^ (p / (p - 2)) ≤ N i := by
    intro i
    have hNpos := hN i
    have h0 : N i ≤ P i := by
      have h := hne i
      linarith [mul_nonneg (mul_nonneg hb.le (hD i)) hDs]
    have h1 : N i ≤ S ^ (-p / 2) * N i ^ (p / 2) := h0.trans (hsob i)
    have hSS : S ^ (p / 2) * S ^ (-p / 2) = 1 := by
      rw [← Real.rpow_add hS]
      have e0 : p / 2 + -p / 2 = 0 := by ring
      rw [e0, Real.rpow_zero]
    have h2 : S ^ (p / 2) * N i ≤ N i ^ (p / 2) := by
      have h := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hS.le (p / 2))
      rw [← mul_assoc, hSS, one_mul] at h
      exact h
    have h3 : S ^ (p / 2) ≤ N i ^ (p / 2 - 1) := by
      rw [Real.rpow_sub_one hNpos.ne', le_div_iff₀ hNpos]
      exact h2
    have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hS.le (p / 2)) h3
      (div_nonneg zero_le_two hp2.le)
    rw [← Real.rpow_mul hS.le, ← Real.rpow_mul hNpos.le] at h4
    have e1 : p / 2 * (2 / (p - 2)) = p / (p - 2) := by
      rw [div_mul_div_comm, mul_comm p 2, mul_div_mul_left _ _ two_ne_zero]
    have e2 : (p / 2 - 1) * (2 / (p - 2)) = 1 := by
      have e3 : p / 2 - 1 = (p - 2) / 2 := by ring
      rw [e3, div_mul_div_comm, mul_comm (p - 2) 2, div_self (mul_ne_zero two_ne_zero hp2.ne')]
    rw [e1, e2, Real.rpow_one] at h4
    exact h4
  have hsumN : ((k + 1 : ℕ) : ℝ) * S ^ (p / (p - 2)) ≤ ∑ i, N i := by
    calc ((k + 1 : ℕ) : ℝ) * S ^ (p / (p - 2)) = ∑ _i : Fin (k + 1), S ^ (p / (p - 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i, N i := Finset.sum_le_sum fun i _ => hNi i
  have hc0 : 0 < (p - 2) / (4 * p) := div_pos hp2 (by positivity)
  have hneg' : (4 - p) * ∑ i, P i ≤ 2 * ∑ i, N i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hneg i).le
  have hsum : (∑ i, N i) + b * (∑ i, D i) * (∑ j, D j) = ∑ i, P i := by
    have h := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hne i)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · calc ((k + 1 : ℕ) : ℝ) * ((p - 2) / (4 * p)) * S ^ (p / (p - 2))
        = (p - 2) / (4 * p) * (((k + 1 : ℕ) : ℝ) * S ^ (p / (p - 2))) := by ring
      _ ≤ (p - 2) / (4 * p) * ∑ i, N i := mul_le_mul_of_nonneg_left hsumN hc0.le
  · have hq : 0 < p⁻¹ := inv_pos.mpr hp0
    have hpq : p * p⁻¹ = 1 := mul_inv_cancel₀ hp0.ne'
    have e1 : (p - 2) / (4 * p) = (p - 2) * p⁻¹ / 4 := by ring
    have ha' : p * p⁻¹ * (∑ i, N i) = ∑ i, N i := by rw [hpq, one_mul]
    have hc' : p * p⁻¹ * (∑ i, P i) = ∑ i, P i := by rw [hpq, one_mul]
    rw [e1, one_div]
    nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hneg'), ha', hc']
  · unfold OMA.S_arxiv_2501_12865.energy
    have e1 : (1 / p - 1 / 4) * ∑ i, P i = (∑ i, P i) / p - (∑ i, P i) / 4 := by ring
    have e2 : b / 4 * (∑ i, D i) ^ 2 = (b * (∑ i, D i) * (∑ j, D j)) / 4 := by ring
    rw [e1, e2]
    linarith [hsum]
