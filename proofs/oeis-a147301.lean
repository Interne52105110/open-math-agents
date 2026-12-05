import OMAStatements.S_oeis_a147301
import Mathlib

/-!
The candidate set `Icc 1 (n / 2)` is nonempty for `n ≥ 2`, so its sup is attained and the filtered
set of maximizers is nonempty; `a n` is its minimum. The score is symmetric under `m ↦ n - m`, so
every `m` in `(0, n)` is matched by a candidate, which gives maximality; ties above `n / 2` are
larger than `a n ≤ n / 2`, and ties below are in the filtered set.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a147301.main := by
  intro n hn
  have hsym : ∀ m, m < n →
      OMA.S_oeis_a147301.score n m = OMA.S_oeis_a147301.score n (n - m) := by
    intro m hm
    unfold OMA.S_oeis_a147301.score
    rw [Nat.sub_sub_self hm.le]
    congr 1
    ring
  have hc : ∀ m, m ∈ OMA.S_oeis_a147301.candidates n ↔ 1 ≤ m ∧ m ≤ n / 2 := by
    intro m
    unfold OMA.S_oeis_a147301.candidates
    exact Finset.mem_Icc
  have hne : (OMA.S_oeis_a147301.candidates n).Nonempty := ⟨1, (hc 1).mpr (by omega)⟩
  obtain ⟨i, hi, hieq⟩ := Finset.exists_mem_eq_sup _ hne (OMA.S_oeis_a147301.score n)
  have ht : ((OMA.S_oeis_a147301.candidates n).filter (fun m => OMA.S_oeis_a147301.score n m =
      (OMA.S_oeis_a147301.candidates n).sup (OMA.S_oeis_a147301.score n))).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨hi, hieq.symm⟩⟩
  have ha : OMA.S_oeis_a147301.a n = Finset.min' _ ht := dif_pos ht
  have hmem := Finset.min'_mem _ ht
  rw [← ha] at hmem
  obtain ⟨hmc, hbest⟩ := Finset.mem_filter.mp hmem
  have hab := (hc _).mp hmc
  have hle : ∀ m ∈ OMA.S_oeis_a147301.candidates n,
      OMA.S_oeis_a147301.score n m ≤ OMA.S_oeis_a147301.score n (OMA.S_oeis_a147301.a n) := by
    intro m hm
    rw [hbest]
    exact Finset.le_sup hm
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro m hm0 hmn
    by_cases h2 : m ≤ n / 2
    · exact hle m ((hc m).mpr ⟨hm0, h2⟩)
    · rw [hsym m hmn]
      exact hle (n - m) ((hc _).mpr (by omega))
  · intro m hm0 _ heq
    by_cases h2 : m ≤ n / 2
    · have hs : OMA.S_oeis_a147301.score n m =
          (OMA.S_oeis_a147301.candidates n).sup (OMA.S_oeis_a147301.score n) := heq.trans hbest
      rw [ha]
      exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨(hc m).mpr ⟨hm0, h2⟩, hs⟩)
    · omega
