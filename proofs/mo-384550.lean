import OMAStatements.S_mo_384550
import Mathlib

/-!
The Wasserstein quantity `W1` satisfies the triangle inequality and is symmetric, for arbitrary
measures, because both facts hold pointwise for each Lipschitz test function. Hence on the
two-sided deviation event one of the two one-sample deviations must exceed its threshold, and the
bound follows from monotonicity and subadditivity of the probability measure.
-/

open MeasureTheory in
open OMA.S_mo_384550 in
theorem OMA.solution : type_of% @OMA.S_mo_384550.main := by
  intro E Ω _ _ _ _ _ _ P _ μ ν _ _ _ _ _ _ _ X Y _ _ a b
  have tri : ∀ α β γ : Measure E, W1 α γ ≤ W1 α β + W1 β γ := by
    intro α β γ
    unfold W1
    refine iSup_le fun f => ?_
    calc ENNReal.ofReal |(∫ x, f.val x ∂α) - (∫ x, f.val x ∂γ)|
        ≤ ENNReal.ofReal (|(∫ x, f.val x ∂α) - (∫ x, f.val x ∂β)|
            + |(∫ x, f.val x ∂β) - (∫ x, f.val x ∂γ)|) :=
          ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
      _ = ENNReal.ofReal |(∫ x, f.val x ∂α) - (∫ x, f.val x ∂β)|
            + ENNReal.ofReal |(∫ x, f.val x ∂β) - (∫ x, f.val x ∂γ)| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ _ := add_le_add (le_iSup_of_le f le_rfl) (le_iSup_of_le f le_rfl)
  have symm : ∀ α β : Measure E, W1 α β = W1 β α := by
    intro α β
    unfold W1
    exact iSup_congr fun f => by rw [abs_sub_comm]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_contra hne
  rw [Set.mem_union, not_or] at hne
  obtain ⟨h1, h2⟩ := hne
  rw [Set.mem_ofPred_eq, not_lt] at h1 h2
  have hω' : _ ∨ _ := hω
  rcases hω' with h | h
  · have key : W1 μ.toMeasure ν.toMeasure
        ≤ W1 (empirical (X ω)) (empirical (Y ω)) + (a + b) :=
      calc W1 μ.toMeasure ν.toMeasure
          ≤ W1 μ.toMeasure (empirical (X ω)) + W1 (empirical (X ω)) ν.toMeasure := tri _ _ _
        _ ≤ W1 μ.toMeasure (empirical (X ω))
            + (W1 (empirical (X ω)) (empirical (Y ω)) + W1 (empirical (Y ω)) ν.toMeasure) :=
          add_le_add le_rfl (tri _ _ _)
        _ ≤ a + (W1 (empirical (X ω)) (empirical (Y ω)) + b) :=
          add_le_add h1 (add_le_add le_rfl ((symm _ _).trans_le h2))
        _ = W1 (empirical (X ω)) (empirical (Y ω)) + (a + b) := by ring
    exact absurd h (not_lt.2 key)
  · have key : W1 (empirical (X ω)) (empirical (Y ω))
        ≤ W1 μ.toMeasure ν.toMeasure + (a + b) :=
      calc W1 (empirical (X ω)) (empirical (Y ω))
          ≤ W1 (empirical (X ω)) μ.toMeasure + W1 μ.toMeasure (empirical (Y ω)) := tri _ _ _
        _ ≤ W1 (empirical (X ω)) μ.toMeasure
            + (W1 μ.toMeasure ν.toMeasure + W1 ν.toMeasure (empirical (Y ω))) :=
          add_le_add le_rfl (tri _ _ _)
        _ ≤ a + (W1 μ.toMeasure ν.toMeasure + b) :=
          add_le_add ((symm _ _).trans_le h1) (add_le_add le_rfl h2)
        _ = W1 μ.toMeasure ν.toMeasure + (a + b) := by ring
    exact absurd h (not_lt.2 key)
