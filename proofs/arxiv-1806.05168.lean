import OMAStatements.S_arxiv_1806_05168
import Mathlib

/-!
Pointwise, merging after lowering equals lowering after merging plus twice the Turner merge, and
splitting after lowering plus twice the Turner split equals lowering after splitting. Summing these
identities and using the hypothesis that the differential is twice B gives the result with
L = nu B + M - S and E = nu B - S, where M and S are the Turner sums.
-/

open OMA.S_arxiv_1806_05168 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_05168.main := by
  intro I W T _ _ _ s ν m d hm hd x y B hB
  have h1 : ∀ (t : W →+ W) (z : TwoLabels W),
      merge (lowerTwo t z) = lowerOne t (merge z) + (turnerMerge z + turnerMerge z) := by
    rintro t ⟨⟨a, b⟩, ⟨c, e⟩⟩
    refine Prod.ext ?_ ?_
    · show t a + b + c = t a + (b + c) + (0 + 0)
      abel
    · show t b + e + (t c + e) = t (b + c) + (e + e)
      rw [map_add]
      abel
  have h2 : ∀ (t : W →+ W) (z : Labels W),
      split (lowerOne t z) + (turnerSplit z + turnerSplit z) = lowerTwo t (split z) := by
    rintro t ⟨p, q⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · show 0 + (p + p) = t 0 + p + p
      rw [map_zero]
      abel
    · show t p + q + (0 + 0) = t p + q
      abel
    · show t p + q + (0 + 0) = t p + q
      abel
    · show t q + (0 + 0) = t q
      abel
  have hM : ∀ i, m i (merge (lowerTwo (s i) (x i))) =
      ν (m i (merge (x i))) + (m i (turnerMerge (x i)) + m i (turnerMerge (x i))) := by
    intro i
    rw [h1, map_add, map_add, ← hm]
  have hD : ∀ i, d i (split (lowerOne (s i) (y i))) =
      ν (d i (split (y i))) - (d i (turnerSplit (y i)) + d i (turnerSplit (y i))) := by
    intro i
    rw [hd, ← h2, map_add, map_add]
    abel
  refine ⟨ν B + (∑ i, m i (turnerMerge (x i))) - ∑ i, d i (turnerSplit (y i)),
    ν B - ∑ i, d i (turnerSplit (y i)), ?_, by abel⟩
  unfold differential at hB ⊢
  have hν := congrArg ν hB
  rw [map_add, map_add, map_sum, map_sum] at hν
  have h3 := eq_sub_of_add_eq hν
  simp only [hM, hD, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h3]
  abel
