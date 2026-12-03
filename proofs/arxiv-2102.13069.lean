import OMAStatements.S_arxiv_2102_13069
import Mathlib

/-!
Counting the pairs `(G, x)` fibre by fibre over `G` gives
`pairCount κ A = ∑ G, if A G then partitionCount κ G else 0`, and for the trivial event the
sum of all partition counts. Both uniform means are these sums divided by the same nonzero
number of sign matrices, which cancels in the quotient.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13069.main := by
  intro m n κ A _ _ _ _
  classical
  have keyN : ∀ (P : OMA.S_arxiv_2102_13069.SignMatrix m n → Prop) [DecidablePred P],
      OMA.S_arxiv_2102_13069.pairCount κ P =
        ∑ G, if P G then OMA.S_arxiv_2102_13069.partitionCount κ G else 0 := by
    intro P _
    unfold OMA.S_arxiv_2102_13069.pairCount OMA.S_arxiv_2102_13069.partitionCount
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases hP : P G
    · rw [if_pos hP, Finset.card_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hs : OMA.S_arxiv_2102_13069.satisfies κ G y
      · rw [if_pos (And.intro hP hs), if_pos hs]
      · rw [if_neg (show ¬ (P G ∧ OMA.S_arxiv_2102_13069.satisfies κ G y) from
          fun h => hs h.2), if_neg hs]
    · rw [if_neg hP]
      exact Finset.sum_eq_zero fun y _ =>
        if_neg (show ¬ (P G ∧ OMA.S_arxiv_2102_13069.satisfies κ G y) from fun h => hP h.1)
  have key : ∀ (P : OMA.S_arxiv_2102_13069.SignMatrix m n → Prop) [DecidablePred P],
      (OMA.S_arxiv_2102_13069.pairCount κ P : ℝ) =
        ∑ G, if P G then (OMA.S_arxiv_2102_13069.partitionCount κ G : ℝ) else 0 := by
    intro P _
    rw [keyN P, Nat.cast_sum]
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases hP : P G
    · rw [if_pos hP, if_pos hP]
    · rw [if_neg hP, if_neg hP, Nat.cast_zero]
  have kT : (OMA.S_arxiv_2102_13069.pairCount κ
      (fun _ : OMA.S_arxiv_2102_13069.SignMatrix m n => True) : ℝ) =
        ∑ G : OMA.S_arxiv_2102_13069.SignMatrix m n,
          (OMA.S_arxiv_2102_13069.partitionCount κ G : ℝ) := by
    rw [key (fun _ => True)]
    exact Finset.sum_congr rfl fun _ _ => if_pos trivial
  have hc : (Fintype.card (OMA.S_arxiv_2102_13069.SignMatrix m n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [key A, kT]
  unfold OMA.S_arxiv_2102_13069.uniformMean
  rw [div_div_div_cancel_right₀ hc]
