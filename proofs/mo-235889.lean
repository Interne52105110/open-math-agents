import OMAStatements.S_mo_235889
import Mathlib

/-!
Take U = (0,1) ∪ (1,2), S = {0,1,2} and F constant equal to 1. The frontier of U is S,
the integral of F' = 0 over U is 0, while the boundary sum is a sum of three numbers
each equal to 1 or -1, which is odd hence never 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235889.main := by
  refine ⟨Set.Ioo 0 1 ∪ Set.Ioo 1 2, {0, 1, 2}, fun _ => 1, isOpen_Ioo.union isOpen_Ioo, ?_, ?_,
    inferInstance, (Finset.finite_toSet _).isClosed.closure_eq, contDiff_const, ?_⟩
  · exact (Metric.isBounded_Icc (0:ℝ) 2).subset (Set.union_subset
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by norm_num)))
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) le_rfl)))
  · rw [frontier, closure_union, closure_Ioo (by norm_num), closure_Ioo (by norm_num),
      (isOpen_Ioo.union isOpen_Ioo).interior_eq]
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Icc, Set.mem_Ioo, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      rw [not_or, not_or] at hne
      obtain ⟨a, b, c⟩ := hne
      rcases h1 with ⟨p, q⟩ | ⟨p, q⟩
      · exact h2 (Or.inl ⟨lt_of_le_of_ne p (Ne.symm a), lt_of_le_of_ne q b⟩)
      · exact h2 (Or.inr ⟨lt_of_le_of_ne p (Ne.symm b), lt_of_le_of_ne q c⟩)
    · rintro (rfl | rfl | rfl) <;> norm_num
  · intro ν hν
    have h0 := hν 0 (by simp)
    have h1 := hν 1 (by simp)
    have h2 := hν 2 (by simp)
    rw [abs_eq zero_le_one] at h0 h1 h2
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton,
      deriv_const', MeasureTheory.integral_zero]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      · rw [h0, h1, h2]; norm_num
