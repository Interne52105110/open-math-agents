import OMAStatements.S_mo_400713
import Mathlib

/-!
(a) The trace of A^3 is a sum of products of entries over closed walks i, j, k; a sum or a
product of natural numbers is positive iff some term, resp. every factor, is positive, and an
entry is positive iff the two indices differ and the distance meets the threshold.
(b) Take a triple of distinct indices maximizing the candidate value; that value is one of its
three distances, and by (a) the trace is positive iff t is at most that value.
-/

theorem OMA.solution : type_of% @OMA.S_mo_400713.main := by
  intro α _ n p
  have ha : ∀ t : ℝ, 0 < (OMA.S_mo_400713.adjacency p t * OMA.S_mo_400713.adjacency p t *
      OMA.S_mo_400713.adjacency p t).trace ↔
      ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ OMA.S_mo_400713.candidate p i j k := by
    intro t
    have hpos : ∀ i j, 0 < OMA.S_mo_400713.adjacency p t i j ↔
        i ≠ j ∧ t ≤ dist (p i) (p j) := by
      intro i j
      simp only [OMA.S_mo_400713.adjacency]
      split_ifs with h
      · exact iff_of_true Nat.one_pos h
      · exact iff_of_false (lt_irrefl 0) h
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_pos_iff,
      Finset.mem_univ, true_and, CanonicallyOrderedAdd.mul_pos]
    constructor
    · rintro ⟨i, k, ⟨j, h1, h2⟩, h3⟩
      obtain ⟨hij, dij⟩ := (hpos i j).1 h1
      obtain ⟨hjk, djk⟩ := (hpos j k).1 h2
      obtain ⟨hki, dki⟩ := (hpos k i).1 h3
      exact ⟨i, j, k, hij, hjk, hki, le_min dij (le_min djk dki)⟩
    · rintro ⟨i, j, k, hij, hjk, hki, h⟩
      have h' := le_min_iff.mp h
      have h'' := le_min_iff.mp h'.2
      exact ⟨i, k, ⟨j, (hpos i j).2 ⟨hij, h'.1⟩, (hpos j k).2 ⟨hjk, h''.1⟩⟩,
        (hpos k i).2 ⟨hki, h''.2⟩⟩
  refine ⟨fun t => ha t, fun hn => ?_⟩
  have hne : (Finset.univ.filter (fun q : Fin n × Fin n × Fin n =>
      q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.2.2 ≠ q.1)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.ne_of_val_ne (by simp), Fin.ne_of_val_ne (by simp),
        Fin.ne_of_val_ne (by simp)⟩⟩
  obtain ⟨q, hqS, hqmax⟩ := Finset.exists_max_image _
    (fun q : Fin n × Fin n × Fin n => OMA.S_mo_400713.candidate p q.1 q.2.1 q.2.2) hne
  have hd := (Finset.mem_filter.mp hqS).2
  have key : ∀ t : ℝ, (∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
      t ≤ OMA.S_mo_400713.candidate p i j k) ↔
      t ≤ OMA.S_mo_400713.candidate p q.1 q.2.1 q.2.2 := by
    intro t
    constructor
    · rintro ⟨i, j, k, hij, hjk, hki, h⟩
      exact h.trans (hqmax (i, j, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hjk, hki⟩))
    · intro ht
      exact ⟨q.1, q.2.1, q.2.2, hd.1, hd.2.1, hd.2.2, ht⟩
  suffices fin : ∃ i j : Fin n, i ≠ j ∧
      OMA.S_mo_400713.candidate p q.1 q.2.1 q.2.2 = dist (p i) (p j) by
    obtain ⟨i, j, hij, hm⟩ := fin
    exact ⟨i, j, hij, fun t => (ha t).trans ((key t).trans (by rw [hm]))⟩
  rcases min_choice (dist (p q.1) (p q.2.1))
      (min (dist (p q.2.1) (p q.2.2)) (dist (p q.2.2) (p q.1))) with h | h
  · exact ⟨q.1, q.2.1, hd.1, h⟩
  · rcases min_choice (dist (p q.2.1) (p q.2.2)) (dist (p q.2.2) (p q.1)) with h' | h'
    · exact ⟨q.2.1, q.2.2, hd.2.1, h.trans h'⟩
    · exact ⟨q.2.2, q.1, hd.2.2, h.trans h'⟩
