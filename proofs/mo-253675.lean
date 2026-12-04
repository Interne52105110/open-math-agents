import OMAStatements.S_mo_253675
import Mathlib

/-!
Counterexample: S = the rationals of [0, 1]. It is bounded and countable, so dimH S = 0, but every
ε-neighbourhood of S contains (0, 1), so it has volume at least 1, which beats C * ε for small ε.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253675.main) := by
  intro h
  obtain ⟨C, hC, δ, hδ, hb⟩ := h (Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc 0 1)
    ((Metric.isBounded_Icc (0 : ℝ) 1).subset Set.inter_subset_right)
    (dimH_countable ((Set.countable_range _).mono Set.inter_subset_left))
  have hε : ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ C * ε < 1 := by
    refine ⟨min (δ / 2) (1 / (2 * (C + 1))), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · have h1 : min (δ / 2) (1 / (2 * (C + 1))) ≤ 1 / (2 * (C + 1)) := min_le_right _ _
      have h2 : C * min (δ / 2) (1 / (2 * (C + 1))) ≤ C * (1 / (2 * (C + 1))) :=
        mul_le_mul_of_nonneg_left h1 hC
      have h3 : C * (1 / (2 * (C + 1))) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
      linarith
  obtain ⟨ε, hε0, hεδ, hCε⟩ := hε
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆
      {x : ℝ | ∃ y ∈ Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc 0 1, dist x y < ε} := by
    intro x hx
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (x - ε) < min 1 (x + ε) from
      max_lt (lt_min one_pos (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith)))
    obtain ⟨a1, a2⟩ := max_lt_iff.mp hq1
    obtain ⟨b1, b2⟩ := lt_min_iff.mp hq2
    refine ⟨q, ⟨⟨q, rfl⟩, a1.le, b1.le⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hv := (MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub).trans (hb ε hε0 hεδ)
  rw [Real.volume_Ioo, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hε0.le)] at hv
  linarith
