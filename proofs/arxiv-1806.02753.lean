import OMAStatements.S_arxiv_1806_02753
import Mathlib

/-!
Both families are images of intervals under the same injective map `x ↦ (x, x + gap)`, so their
intersection is the image of the intersection of the intervals `(a, a + n]` and `(b, b + n]`,
which has `min (a + n) (b + n) - max a b` elements. For large `n` this is `n - |a - b|`, and
`(n - c) / n` tends to `1`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_02753.main := by
  intro a b gap _
  have hcard : ∀ n : ℕ, (OMA.S_arxiv_1806_02753.shiftedPairs a gap n
      ∩ OMA.S_arxiv_1806_02753.shiftedPairs b gap n).card
        = min (a + n) (b + n) - max a b := by
    intro n
    unfold OMA.S_arxiv_1806_02753.shiftedPairs
    rw [← Finset.map_inter, Finset.card_map, Finset.Ioc_inter_Ioc, Nat.card_Ioc]
  have hlim : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - ((max a b - min a b : ℕ) : ℝ) / n)
      Filter.atTop (nhds 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat
      (((max a b - min a b : ℕ) : ℝ))).const_sub (1 : ℝ)
    simpa using h
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max a b - min a b + 1)] with n hn
  rw [hcard]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e : min (a + n) (b + n) - max a b = n - (max a b - min a b) := by omega
  rw [e, Nat.cast_sub (show max a b - min a b ≤ n by omega), sub_div, div_self hn0]
