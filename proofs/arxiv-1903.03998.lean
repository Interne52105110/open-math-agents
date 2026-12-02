import OMAStatements.S_arxiv_1903_03998
import Mathlib

/-!
The identity holds coloring by coloring. If the new edge is ascending for a coloring, the exponent
goes up by one and `(q + 1) ^ (k + 1) = (q + 1) ^ k + q * (q + 1) ^ k`. Otherwise the exponent is
unchanged and the coloring does not contribute to the term where the edge is strict.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03998.main := by
  intro n m R _ ordinary strict e he x q
  unfold OMA.S_arxiv_1903_03998.llt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hins : (∀ e' ∈ insert e strict, c e'.1 < c e'.2) ↔
      (c e.1 < c e.2 ∧ ∀ e' ∈ strict, c e'.1 < c e'.2) :=
    Finset.forall_mem_insert e strict (fun e' => c e'.1 < c e'.2)
  by_cases hS : ∀ e' ∈ strict, c e'.1 < c e'.2
  · by_cases hP : c e.1 < c e.2
    · rw [if_pos hS, if_pos hS, if_pos (hins.mpr ⟨hP, hS⟩), Finset.filter_insert, if_pos hP,
        Finset.card_insert_of_notMem (fun h => he (Finset.mem_of_mem_filter _ h)), pow_succ]
      ring
    · rw [if_pos hS, if_pos hS, if_neg (fun h => hP (hins.mp h).1), Finset.filter_insert,
        if_neg hP, mul_zero, add_zero]
  · rw [if_neg hS, if_neg hS, if_neg (fun h => hS (hins.mp h).2), mul_zero, add_zero]
