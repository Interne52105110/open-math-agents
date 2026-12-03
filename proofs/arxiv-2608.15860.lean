import OMAStatements.S_arxiv_2608_15860
import Mathlib

/-!
Nine explicit sums or differences of at most two edge changes are the vectors with entry `1` at
the split `0` and at one other split `i`, for `i = 1, …, 9`, and one sum of three edge changes is
the vector with the single entry `2` at the split `0`. A vector `f` with total `2 k` is the
combination of the first nine with coefficients `f i`, plus `k` minus the sum of these
coefficients times the last one.
-/

open OMA.S_arxiv_2608_15860 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15860.main := by
  intro f hf
  obtain ⟨k, hk⟩ := hf
  have gen : ∀ a b c d : Vertex, [a, b, c, d].Nodup → edgeChange a b c d ∈ realizable := by
    intro a b c d h
    unfold realizable
    exact AddSubgroup.subset_closure ⟨a, b, c, d, h, rfl⟩
  have Q : ∀ (i : Split) (g : Split → ℤ), g ∈ realizable →
      (∀ s : Split, (if s = 0 ∨ s = i then (1 : ℤ) else 0) = g s) →
      (fun s : Split => if s = 0 ∨ s = i then (1 : ℤ) else 0) ∈ realizable := by
    intro i g hg h
    have h' : (fun s : Split => if s = 0 ∨ s = i then (1 : ℤ) else 0) = g := funext h
    rw [h']
    exact hg
  have m1 := Q 1 _ (gen 0 1 4 5 (by decide))
    (by intro s; fin_cases s <;> decide +kernel)
  have m2 := Q 2 _ (add_mem (gen 0 4 2 5 (by decide)) (gen 1 2 3 4 (by decide)))
    (by intro s; fin_cases s <;> decide +kernel)
  have m3 := Q 3 _ (gen 0 1 3 4 (by decide))
    (by intro s; fin_cases s <;> decide +kernel)
  have m4 := Q 4 _ (sub_mem (gen 0 1 3 4 (by decide)) (gen 1 5 2 3 (by decide)))
    (by intro s; fin_cases s <;> decide +kernel)
  have m5 := Q 5 _ (gen 0 2 3 5 (by decide))
    (by intro s; fin_cases s <;> decide +kernel)
  have m6 := Q 6 _ (add_mem (gen 0 1 4 5 (by decide)) (gen 1 3 2 5 (by decide)))
    (by intro s; fin_cases s <;> decide +kernel)
  have m7 := Q 7 _ (gen 1 2 3 4 (by decide))
    (by intro s; fin_cases s <;> decide +kernel)
  have m8 := Q 8 _ (sub_mem (gen 0 1 3 4 (by decide)) (gen 0 5 2 4 (by decide)))
    (by intro s; fin_cases s <;> decide +kernel)
  have m9 := Q 9 _ (gen 1 2 4 5 (by decide))
    (by intro s; fin_cases s <;> decide +kernel)
  have m0 : (fun s : Split => if s = 0 then (2 : ℤ) else 0) ∈ realizable := by
    have h : (fun s : Split => if s = 0 then (2 : ℤ) else 0) =
        edgeChange 0 2 3 5 + edgeChange 1 5 2 4 + edgeChange 0 1 3 4 := by
      funext s
      fin_cases s <;> decide +kernel
    rw [h]
    exact add_mem (add_mem (gen 0 2 3 5 (by decide)) (gen 1 5 2 4 (by decide)))
      (gen 0 1 3 4 (by decide))
  have P : ∀ i : Split, i ≠ 0 →
      (fun s : Split => if s = 0 ∨ s = i then (1 : ℤ) else 0) ∈ realizable := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact m1
    · exact m2
    · exact m3
    · exact m4
    · exact m5
    · exact m6
    · exact m7
    · exact m8
    · exact m9
  have hS : f 0 + ∑ i ∈ Finset.univ.erase (0 : Split), f i = k + k :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Split))).trans hk
  have key : f = (∑ i ∈ Finset.univ.erase (0 : Split),
        f i • (fun s : Split => if s = 0 ∨ s = i then (1 : ℤ) else 0)) +
      (k - ∑ i ∈ Finset.univ.erase (0 : Split), f i) •
        (fun s : Split => if s = 0 then (2 : ℤ) else 0) := by
    funext s
    rw [Pi.add_apply, Finset.sum_apply]
    by_cases hs : s = 0
    · have h1 : ∀ i ∈ Finset.univ.erase (0 : Split),
          (f i • (fun s : Split => if s = 0 ∨ s = i then (1 : ℤ) else 0)) s = f i := by
        intro i _
        simp [hs]
      have h2 : ((k - ∑ i ∈ Finset.univ.erase (0 : Split), f i) •
          (fun s : Split => if s = 0 then (2 : ℤ) else 0)) s =
          (k - ∑ i ∈ Finset.univ.erase (0 : Split), f i) * 2 := by
        simp [hs]
      rw [Finset.sum_congr rfl h1, h2, hs]
      linarith
    · have h1 : ∀ i ∈ Finset.univ.erase (0 : Split),
          (f i • (fun s : Split => if s = 0 ∨ s = i then (1 : ℤ) else 0)) s =
            if i = s then f i else 0 := by
        intro i _
        by_cases his : i = s
        · subst his
          simp
        · have his' : ¬ s = i := fun h => his h.symm
          simp [hs, his, his']
      have h2 : ((k - ∑ i ∈ Finset.univ.erase (0 : Split), f i) •
          (fun s : Split => if s = 0 then (2 : ℤ) else 0)) s = 0 := by
        simp [hs]
      rw [Finset.sum_congr rfl h1, h2, Finset.sum_ite_eq',
        if_pos (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩), add_zero]
  rw [key]
  refine add_mem (sum_mem ?_) (zsmul_mem m0 _)
  intro i hi
  exact zsmul_mem (P i (Finset.ne_of_mem_erase hi)) (f i)
