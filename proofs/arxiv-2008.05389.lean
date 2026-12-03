import OMAStatements.S_arxiv_2008_05389
import Mathlib

/-!
Each term of the outer sum is at least `2 / r`: the inner sum is a sum of positive increments of
the increasing sequence `t`, and `0 < cos φ ≤ 1` gives `2 / (r cos φ) ≥ 2 / r`. So the `n`-th
partial sum is at least `n * (2 / r)`, which tends to infinity.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_05389.main := by
  intro r t φ i hr ht _ _ hφ
  have hterm : ∀ k, 2 / r ≤ (∑ j ∈ Finset.Ico (i k) (i (k + 1)), (t (j + 1) - t j)) +
      2 / (r * Real.cos (φ (i (k + 1)))) := by
    intro k
    have h1 : 0 ≤ ∑ j ∈ Finset.Ico (i k) (i (k + 1)), (t (j + 1) - t j) :=
      Finset.sum_nonneg fun j _ => sub_nonneg.mpr (ht (Nat.lt_add_one j)).le
    have hc : 0 < Real.cos (φ (i (k + 1))) := Real.cos_pos_of_mem_Ioo (hφ k)
    have hc1 : Real.cos (φ (i (k + 1))) ≤ 1 := Real.cos_le_one _
    have h2 : 2 / r ≤ 2 / (r * Real.cos (φ (i (k + 1)))) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hr hc) (mul_le_of_le_one_right hr.le hc1)
    linarith
  have hsum : ∀ n : ℕ, (n : ℝ) * (2 / r) ≤ ∑ k ∈ Finset.range n,
      ((∑ j ∈ Finset.Ico (i k) (i (k + 1)), (t (j + 1) - t j)) +
        2 / (r * Real.cos (φ (i (k + 1))))) := by
    intro n
    have h := Finset.card_nsmul_le_sum (Finset.range n)
      (fun k => (∑ j ∈ Finset.Ico (i k) (i (k + 1)), (t (j + 1) - t j)) +
        2 / (r * Real.cos (φ (i (k + 1))))) (2 / r) (fun k _ => hterm k)
    rwa [Finset.card_range, nsmul_eq_mul] at h
  exact Filter.tendsto_atTop_mono hsum
    (tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos two_pos hr))
