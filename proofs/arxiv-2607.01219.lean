import OMAStatements.S_arxiv_2607_01219
import Mathlib

/-!
Since `Δ` is even, `w (m + Δ) = w m` for `m ≥ P`, so every window sum
`∑ m ∈ Ico a (a + Δ), w m` with `a ≥ P` equals the one starting at `P`, which is `Δ * χ`
(induction on `a`). Splitting `Ico L (j + Δ + p + 1)` at `j + p + 1` then shows
`f (j + Δ) - f j = Δ * χ - Δ * χ = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_01219.main := by
  intro b L P Δ p hLP hΔ hev hp _ hper j hj w χ f
  have hw : ∀ m ≥ P, w (m + Δ) = w m := by
    intro m hm
    simp only [w]
    rw [hper m hm, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), hev.neg_one_zpow, mul_one]
  have win : ∀ a, P ≤ a →
      ∑ m ∈ Finset.Ico a (a + Δ), w m = ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    intro a ha
    induction a, ha using Int.leInduction with
    | base => rfl
    | succ a ha ih =>
      rw [← ih]
      have e1 : ∑ m ∈ Finset.Ico a (a + Δ + 1), w m = w (a + Δ) + ∑ m ∈ Finset.Ico a (a + Δ), w m := by
        rw [← Finset.insert_Ico_right_eq_Ico_add_one (by linarith : a ≤ a + Δ),
          Finset.sum_insert Finset.right_notMem_Ico]
      have e2 : ∑ m ∈ Finset.Ico a (a + Δ + 1), w m =
          w a + ∑ m ∈ Finset.Ico (a + 1) (a + Δ + 1), w m := by
        rw [← Finset.insert_Ico_add_one_left_eq_Ico (by linarith : a < a + Δ + 1),
          Finset.sum_insert (by simp)]
      rw [show a + 1 + Δ = a + Δ + 1 by ring]
      have := hw a ha
      linarith
  have hsplit : ∑ m ∈ Finset.Ico L (j + Δ + p + 1), w m =
      ∑ m ∈ Finset.Ico L (j + p + 1), w m + ∑ m ∈ Finset.Ico (j + p + 1) (j + p + 1 + Δ), w m := by
    rw [show j + Δ + p + 1 = j + p + 1 + Δ by ring,
      ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
      Finset.Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
  have hwin := win (j + p + 1) (by linarith)
  have hΔq : (Δ : ℚ) ≠ 0 := Int.cast_ne_zero.2 hΔ.ne'
  simp only [f, χ]
  rw [Int.cast_add, hsplit, hwin]
  linear_combination (-(∑ m ∈ Finset.Ico P (P + Δ), w m)) * mul_inv_cancel₀ hΔq
