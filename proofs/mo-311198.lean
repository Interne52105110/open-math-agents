import OMAStatements.S_mo_311198
import Mathlib

/-!
A cover of `M` by `n` closed balls of radius `ε` is a countable cover (padded with empty sets)
by sets of diameter at most `2 ε`, so the content is at most `n * (2 ε) ^ k`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_311198.main := by
  intro d k M ε hε
  set δ := ENNReal.ofReal (2 * ε) with hδ
  unfold OMA.S_mo_311198.coveringNumber
  refine le_iInf fun n => le_iInf fun ⟨p, hp⟩ => ?_
  apply ENNReal.div_le_of_le_mul
  let U : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m =>
    if h : m < n then Metric.closedBall (p ⟨m, h⟩) ε else ∅
  have hcov : M ⊆ ⋃ m, U m := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hp hx)
    rw [Set.mem_iUnion]
    exact ⟨i.val, by simp only [U, dif_pos i.isLt]; exact hi⟩
  have hdiam : ∀ m, Metric.ediam (U m) ≤ δ := by
    intro m
    by_cases h : m < n
    · simp only [U, dif_pos h]
      apply Metric.ediam_le_of_forall_dist_le
      intro x hx y hy
      rw [Metric.mem_closedBall] at hx hy
      linarith [dist_triangle_right x y (p ⟨m, h⟩)]
    · simp only [U, dif_neg h, Metric.ediam_empty]
      exact zero_le
  have hsum : ∀ m, (if U m = ∅ then 0 else Metric.ediam (U m) ^ k) ≤
      if m < n then δ ^ k else 0 := by
    intro m
    by_cases h : m < n
    · rw [if_pos h]
      split_ifs
      · exact zero_le
      · exact pow_le_pow_left' (hdiam m) k
    · have hU : U m = ∅ := by simp only [U, dif_neg h]
      rw [if_pos hU, if_neg h]
  calc OMA.S_mo_311198.content k δ M
      ≤ ∑' m, (if U m = ∅ then 0 else Metric.ediam (U m) ^ k) := by
        unfold OMA.S_mo_311198.content
        exact iInf_le_of_le U (iInf_le_of_le hcov (iInf_le_of_le hdiam le_rfl))
    _ ≤ ∑' m, (if m < n then δ ^ k else 0) := ENNReal.tsum_le_tsum hsum
    _ = ∑ m ∈ Finset.range n, (if m < n then δ ^ k else 0) := by
        apply tsum_eq_sum
        intro m hm
        rw [Finset.mem_range] at hm
        rw [if_neg hm]
    _ = (n : ENNReal) * δ ^ k := by
        rw [Finset.sum_congr rfl (fun m hm => if_pos (Finset.mem_range.1 hm)), Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
