import OMAStatements.S_mo_72683
import Mathlib

/-!
Remove the largest jump from a lower set of indices and telescope
the increments of an arbitrary function. Both exponential formulas
follow by rewriting each increment and collecting terms.
-/

open OMA.S_mo_72683 in
theorem OMA.solution : type_of% @OMA.S_mo_72683.main := by
  intro n x t d ht
  have tel (f : ℝ → ℝ) (s : Finset (Fin n))
      (hs : ∀ i ∈ s, ∀ j, j < i → j ∈ s) :
      f (x + ∑ i ∈ s, d i) - f x =
        ∑ i ∈ s, (f (jumpPathLeft x t d (t i) + d i) - f (jumpPathLeft x t d (t i))) := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert a s ha ih =>
      have hn : a ∉ s := fun h => (lt_irrefl a) (ha a h)
      have e : Finset.univ.filter (fun i => t i < t a) = s := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht.lt_iff_lt]
        exact ⟨fun h => (Finset.mem_insert.mp (hs a (Finset.mem_insert_self _ _) i h)).resolve_left
          h.ne, ha i⟩
      have hl : jumpPathLeft x t d (t a) = x + ∑ i ∈ s, d i := by
        unfold jumpPathLeft
        rw [e]
      have low : ∀ i ∈ s, ∀ j, j < i → j ∈ s := by
        intro i hi j hj
        exact (Finset.mem_insert.mp (hs i (Finset.mem_insert_of_mem hi) j hj)).resolve_left
          (hj.trans (ha i hi)).ne
      rw [Finset.sum_insert hn, Finset.sum_insert hn, ← ih low, hl,
        add_comm (d a), ← add_assoc]
      ring
  have formula (f : ℝ → ℝ) (T : ℝ) :=
    tel f (Finset.univ.filter (fun i => t i ≤ T)) (by
      intro i hi j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ht hj).le.trans (Finset.mem_filter.mp hi).2⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have e : Finset.univ.filter (fun i => t i ≤ t k) =
        insert k (Finset.univ.filter (fun i => t i < t k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        ht.le_iff_le, ht.lt_iff_lt]
      exact le_iff_eq_or_lt
    unfold jumpPath jumpPathLeft
    rw [e, Finset.sum_insert (by simp)]
    ring
  · intro f g T
    unfold jumpPath jumpMeasureInt
    rw [formula, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro T
    unfold jumpPath jumpMeasureInt
    rw [formula]
    constructor
    · apply Finset.sum_congr rfl
      intro i _
      rw [Real.exp_add]
      ring
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.exp_add]
      ring
