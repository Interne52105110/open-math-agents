import OMAStatements.S_mo_504534
import Mathlib

/-!
Take the interval `(0, 1)`, whose frontier is `{0, 1}` (two points). For `0 < r < 1/2` the inner
layer `{x ∈ (0, 1) | 0 < d(x, {0, 1}) < r}` is `(0, r) ∪ (1 - r, 1)`, an open set whose frontier is
`{0, r, 1 - r, 1}` (four points). So the counting function is eventually `4` as `r → 0⁺`, and it
cannot tend to `2`.
-/

open Metric Filter Set in
theorem OMA.solution : type_of% @OMA.S_mo_504534.main := by
  refine ⟨0, 1, one_pos, ?_⟩
  rw [frontier_Ioo (zero_lt_one' ℝ), Set.ncard_pair (zero_ne_one' ℝ)]
  have hne : ({0, 1} : Set ℝ).Nonempty := ⟨0, by simp⟩
  have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < infDist x {0, 1} := by
    intro x hx
    have h1 : min x (1 - x) ≤ infDist x {0, 1} := by
      rw [le_infDist hne]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · rw [Real.dist_eq, abs_of_pos (by linarith [hx.1])]
        linarith [min_le_left x (1 - x)]
      · rw [Real.dist_eq, abs_of_neg (by linarith [hx.2])]
        linarith [min_le_right x (1 - x)]
    exact lt_of_lt_of_le (lt_min hx.1 (by linarith [hx.2])) h1
  have key : ∀ r ∈ Ioo (0 : ℝ) (1 / 2), (frontier {x ∈ Ioo (0 : ℝ) 1 |
      0 < infDist x {0, 1} ∧ infDist x {0, 1} < r}).ncard = 4 := by
    intro r hr
    obtain ⟨hr0, hr1⟩ := hr
    have hS : {x ∈ Ioo (0 : ℝ) 1 | 0 < infDist x {0, 1} ∧ infDist x {0, 1} < r} =
        Ioo 0 r ∪ Ioo (1 - r) 1 := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨hx0, hx1⟩, _, hlt⟩
        rw [infDist_lt_iff hne] at hlt
        obtain ⟨y, hy, hd⟩ := hlt
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rw [Real.dist_eq, abs_lt] at hd
        rcases hy with rfl | rfl
        · exact Or.inl ⟨hx0, by linarith [hd.2]⟩
        · exact Or.inr ⟨by linarith [hd.1], hx1⟩
      · intro hx
        have hx01 : 0 < x ∧ x < 1 := by
          rcases hx with h | h
          · exact ⟨h.1, by linarith [h.2]⟩
          · exact ⟨by linarith [h.1], h.2⟩
        refine ⟨hx01, hpos x hx01, ?_⟩
        rw [infDist_lt_iff hne]
        rcases hx with h | h
        · refine ⟨0, by simp, ?_⟩
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [h.1, h.2]
        · refine ⟨1, by simp, ?_⟩
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [h.1, h.2]
    have hopen : IsOpen (Ioo (0 : ℝ) r ∪ Ioo (1 - r) 1) := isOpen_Ioo.union isOpen_Ioo
    have hF : frontier (Ioo (0 : ℝ) r ∪ Ioo (1 - r) 1) = {0, r, 1 - r, 1} := by
      rw [hopen.frontier_eq, closure_union, closure_Ioo hr0.ne,
        closure_Ioo (by linarith : 1 - r < 1).ne]
      ext x
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Icc, Set.mem_Ioo, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
        · rcases a.lt_or_eq with a | a
          · rcases b.lt_or_eq with b | b
            · exact absurd (Or.inl ⟨a, b⟩) h2
            · exact Or.inr (Or.inl b)
          · exact Or.inl a.symm
        · rcases a.lt_or_eq with a | a
          · rcases b.lt_or_eq with b | b
            · exact absurd (Or.inr ⟨a, b⟩) h2
            · exact Or.inr (Or.inr (Or.inr b))
          · exact Or.inr (Or.inr (Or.inl a.symm))
      · rintro (rfl | rfl | rfl | rfl)
        · refine ⟨Or.inl ⟨le_refl _, hr0.le⟩, fun h => ?_⟩
          rcases h with h | h <;> linarith [h.1, h.2]
        · refine ⟨Or.inl ⟨hr0.le, le_refl _⟩, fun h => ?_⟩
          rcases h with h | h <;> linarith [h.1, h.2]
        · refine ⟨Or.inr ⟨le_refl _, by linarith⟩, fun h => ?_⟩
          rcases h with h | h <;> linarith [h.1, h.2]
        · refine ⟨Or.inr ⟨by linarith, le_refl _⟩, fun h => ?_⟩
          rcases h with h | h <;> linarith [h.1, h.2]
    rw [hS, hF]
    have n1 : (0 : ℝ) ∉ ({r, 1 - r, 1} : Set ℝ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith
    have n2 : r ∉ ({1 - r, 1} : Set ℝ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> linarith
    have n3 : (1 - r) ≠ 1 := by
      intro h
      linarith
    rw [Set.ncard_insert_of_notMem n1, Set.ncard_insert_of_notMem n2, Set.ncard_pair n3]
  intro h
  have hev : (fun r : ℝ => ((frontier {x ∈ Ioo (0 : ℝ) 1 |
      0 < infDist x {0, 1} ∧ infDist x {0, 1} < r}).ncard : ℝ)) =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun _ => (4 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    rw [key r hr]
    norm_num
  have h4 := Filter.Tendsto.congr' hev h
  have := tendsto_nhds_unique h4 tendsto_const_nhds
  norm_num at this
