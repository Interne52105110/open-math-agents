import OMAStatements.S_mo_127761
import Mathlib

/-!
Entrywise checks. For `L * U = W`: when `j` is not the last column, `U k j = [k = j]`, so the
entry is `L i j = W i j`. In the last column the entry is
`2^i - ∑_{k<i} 2^k = 1`, proved from the closed form of the partial sums
`∑_{k<m} L i k 2^k = -(2^m - 1)` for `m ≤ i` and `= 1` for `m > i`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_127761.main := by
  intro n hn
  have hg : ∀ i m : ℕ, ∑ k ∈ Finset.range m,
      (if i = k then (1 : ℝ) else if k < i then -1 else 0) * 2 ^ k =
      if m ≤ i then -((2 : ℝ) ^ m - 1) else 1 := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      rcases lt_trichotomy m i with h | h | h
      · rw [if_pos h.le, if_pos (by omega : m + 1 ≤ i), if_neg (by omega : i ≠ m), if_pos h]
        ring
      · subst h
        rw [if_pos le_rfl, if_neg (by omega : ¬ m + 1 ≤ m), if_pos rfl]
        ring
      · rw [if_neg (by omega : ¬ m ≤ i), if_neg (by omega : ¬ m + 1 ≤ i),
          if_neg (by omega : i ≠ m), if_neg (by omega : ¬ m < i)]
        ring
  refine ⟨?_, fun i => if_pos rfl, ?_, ?_, ?_, if_pos rfl⟩
  · intro i j
    simp only [OMA.S_mo_127761.wilkinsonMatrix]
    split_ifs <;> norm_num
  · intro i j h
    have hij : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
    simp only [OMA.S_mo_127761.wilkinsonL]
    rw [if_neg hij, if_neg (by omega)]
  · intro i j h
    have hij : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
    have hi := i.isLt
    simp only [OMA.S_mo_127761.wilkinsonU]
    rw [if_neg (by omega), if_neg hij]
  · ext i j
    rw [Matrix.mul_apply]
    by_cases hj : j.val = n - 1
    · have hW : OMA.S_mo_127761.wilkinsonMatrix n i j = 1 := if_pos (Or.inr hj)
      rw [hW]
      have h1 : ∀ k : Fin n,
          OMA.S_mo_127761.wilkinsonL n i k * OMA.S_mo_127761.wilkinsonU n k j =
          (if i.val = k.val then (1 : ℝ) else if k.val < i.val then -1 else 0) * 2 ^ k.val := by
        intro k
        simp only [OMA.S_mo_127761.wilkinsonL, OMA.S_mo_127761.wilkinsonU, if_pos hj,
          Fin.ext_iff]
      rw [Finset.sum_congr rfl (fun k _ => h1 k)]
      refine (Fin.sum_univ_eq_sum_range
        (fun k : ℕ => (if i.val = k then (1 : ℝ) else if k < i.val then -1 else 0) * 2 ^ k)
        n).trans ?_
      rw [hg, if_neg (by omega)]
    · have h1 : ∀ k : Fin n,
          OMA.S_mo_127761.wilkinsonL n i k * OMA.S_mo_127761.wilkinsonU n k j =
          if k = j then OMA.S_mo_127761.wilkinsonL n i j else 0 := by
        intro k
        simp only [OMA.S_mo_127761.wilkinsonU, if_neg hj]
        by_cases h : k = j
        · subst h
          simp
        · simp [h]
      rw [Finset.sum_congr rfl (fun k _ => h1 k)]
      simp [OMA.S_mo_127761.wilkinsonL, OMA.S_mo_127761.wilkinsonMatrix, hj]
