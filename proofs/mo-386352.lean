import OMAStatements.S_mo_386352
import Mathlib

/-!
Split n = m + k with k = n / 2. The identity is a swap of two finite sums. The cost is
operations m k = 2^k 3^m + 2^m 3^k (binomial theorem over subsets) and cells k = 2^k;
the bounds follow from 6 <= 25/4 and 2 <= 9/4, by parity of n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_386352.main := by
  have hid : ∀ (m k : ℕ) (f : OMA.S_mo_386352.Mask m × OMA.S_mo_386352.Mask k → ZMod 2)
      (y : OMA.S_mo_386352.Mask m × OMA.S_mo_386352.Mask k),
      OMA.S_mo_386352.emit (OMA.S_mo_386352.row f y.1) y.2 = OMA.S_mo_386352.zeta f y := by
    intro m k f y
    unfold OMA.S_mo_386352.emit OMA.S_mo_386352.row OMA.S_mo_386352.zeta
    rw [Finset.sum_product, Finset.sum_comm]
  have h3 : ∀ j : ℕ, ∑ t : Finset (Fin j), 2 ^ t.card = 3 ^ j := by
    intro j
    simpa using Fin.sum_pow_mul_eq_add_pow (n := j) (2 : ℕ) 1
  have hop : ∀ m k : ℕ, OMA.S_mo_386352.operations m k = 2 ^ k * 3 ^ m + 2 ^ m * 3 ^ k := by
    intro m k
    unfold OMA.S_mo_386352.operations
    simp only [Finset.card_powerset, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h3]
  have hcells : ∀ k : ℕ, OMA.S_mo_386352.cells k = 2 ^ k := by
    intro k
    unfold OMA.S_mo_386352.cells
    simp only [Fintype.card_finset, Fintype.card_fin]
  have h6 : ∀ a : ℕ, (6 : ℝ) ^ a ≤ (25 / 4) ^ a := fun a =>
    pow_le_pow_left₀ (by norm_num) (by norm_num) a
  have h2 : ∀ a : ℕ, (2 : ℝ) ^ a ≤ (9 / 4) ^ a := fun a =>
    pow_le_pow_left₀ (by norm_num) (by norm_num) a
  have e1 : ∀ a : ℕ, (2 : ℝ) ^ a * 3 ^ a = 6 ^ a := by
    intro a
    rw [← mul_pow]
    norm_num
  intro n
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' n
  · refine ⟨a, a, by ring, hid a a, ?_, ?_⟩
    · rw [hop]
      push_cast
      have e2 : (5 / 2 : ℝ) ^ (2 * a) = (25 / 4) ^ a := by
        rw [pow_mul]
        norm_num
      rw [e1, e2]
      have := h6 a
      have := pow_nonneg (show (0 : ℝ) ≤ 6 by norm_num) a
      linarith
    · rw [hcells]
      push_cast
      have e2 : (3 / 2 : ℝ) ^ (2 * a) = (9 / 4) ^ a := by
        rw [pow_mul]
        norm_num
      rw [e2]
      exact h2 a
  · refine ⟨a + 1, a, by ring, hid (a + 1) a, ?_, ?_⟩
    · rw [hop]
      push_cast
      have e3 : (2 : ℝ) ^ a * 3 ^ (a + 1) + 2 ^ (a + 1) * 3 ^ a = 5 * (2 ^ a * 3 ^ a) := by
        ring
      have e2 : (5 / 2 : ℝ) ^ (2 * a + 1) = (25 / 4) ^ a * (5 / 2) := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [e3, e1, e2]
      have := h6 a
      have := pow_nonneg (show (0 : ℝ) ≤ 6 by norm_num) a
      linarith
    · rw [hcells]
      push_cast
      have e2 : (3 / 2 : ℝ) ^ (2 * a + 1) = (9 / 4) ^ a * (3 / 2) := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [e2]
      have := h2 a
      have := pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) a
      linarith
