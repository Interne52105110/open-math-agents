import OMAStatements.S_mo_486425
import Mathlib

/-!
Terms outside the cutoff vanish by monotonicity. Split the limit error into three distances.
-/

open OMA.S_mo_486425 in
open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_486425.main := by
  constructor
  · intro N K k h M l f hl hf hK
    unfold kPointSum topKPointSum
    symm
    apply Finset.sum_subset
    · intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
    · intro t ht hn
      have hh : ¬ ∀ r, (t r).val < K :=
        fun g => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2, g⟩)
      push Not at hh
      obtain ⟨r, hr⟩ := hh
      exact hf _ ⟨r, lt_of_le_of_lt (hl (show (⟨K,h⟩ : Fin N) ≤ t r from hr)) hK⟩
  · intro E T L a ht hl hu
    apply Metric.tendsto_atTop.mpr
    intro ε he
    have hp : 0 < ε / 3 := by linarith
    obtain ⟨i, hi⟩ := hu _ hp
    obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp hl _ hp
    let k := max i j
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (ht k) _ hp
    refine ⟨n, fun m hm => ?_⟩
    have h := hi k (le_max_left _ _) m
    rw [← Real.dist_eq] at h
    linarith [hj k (le_max_right _ _), hn m hm, dist_triangle (E m) (T k m) a,
      dist_triangle (T k m) (L k) a]
