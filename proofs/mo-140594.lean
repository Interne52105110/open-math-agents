import OMAStatements.S_mo_140594
import Mathlib

/-!
Take `σ` with positive part `μ⁺ + ν⁺` and negative part `μ⁻ + ν⁻`. On a measurable set `s` the
localisation of a difference `d` to a bounded set `A` takes the value `d⁺(s ∩ A) - d⁻(s ∩ A)`,
all four numbers being finite. Hence the localisation of `σ` is the sum of the localisations of
`μ` and `ν`, and restricting the localisation to `B` further to a measurable `A ⊆ B` gives the
localisation to `A`. The variation of a sum of vector measures is at most the sum of the
variations, so each term of the supremum defining the norm of `σ` is bounded by the sum of the
corresponding terms for `μ` and `ν`, hence by the sum of the two norms, which is finite.
-/

open MeasureTheory Set Metric Bornology in
open scoped ENNReal in
open OMA.S_mo_140594 in
theorem OMA.solution : type_of% @OMA.S_mo_140594.main := by
  intro n p _ μ ν hμ hν
  have hne : ∀ (d : RadonDifference n) (B s : Set (Space n)), IsBounded B →
      d.pos (s ∩ B) ≠ ∞ ∧ d.neg (s ∩ B) ≠ ∞ := by
    intro d B s hB
    have i1 : IsFiniteMeasureOnCompacts d.pos := d.pos_finite
    have i2 : IsFiniteMeasureOnCompacts d.neg := d.neg_finite
    exact ⟨(hB.subset inter_subset_right).measure_lt_top.ne,
      (hB.subset inter_subset_right).measure_lt_top.ne⟩
  have hlocal : ∀ (d : RadonDifference n) (A : Set (Space n)) (hA : IsBounded A)
      (s : Set (Space n)), MeasurableSet s →
      d.localize hA s = (d.pos (s ∩ A)).toReal - (d.neg (s ∩ A)).toReal := by
    intro d A hA s hs
    have i1 : IsFiniteMeasureOnCompacts d.pos := d.pos_finite
    have i2 : IsFiniteMeasureOnCompacts d.neg := d.neg_finite
    have i3 : IsFiniteMeasure (d.pos.restrict A) := finiteRestriction d.pos hA
    have i4 : IsFiniteMeasure (d.neg.restrict A) := finiteRestriction d.neg hA
    have h := Measure.toSignedMeasure_sub_apply (μ := d.pos.restrict A) (ν := d.neg.restrict A) hs
    rw [measureReal_def, measureReal_def, Measure.restrict_apply hs, Measure.restrict_apply hs]
      at h
    exact h
  have hfin : ∀ a b : Measure (Space n), IsFiniteMeasureOnCompacts a →
      IsFiniteMeasureOnCompacts b → IsFiniteMeasureOnCompacts (a + b) := by
    intro a b ha hb
    refine ⟨fun K hK => ?_⟩
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩
  obtain ⟨σ, hσp, hσn⟩ : ∃ σ : RadonDifference n, σ.pos = μ.pos + ν.pos ∧
      σ.neg = μ.neg + ν.neg :=
    ⟨⟨μ.pos + ν.pos, μ.neg + ν.neg, hfin _ _ μ.pos_finite ν.pos_finite,
      hfin _ _ μ.neg_finite ν.neg_finite⟩, rfl, rfl⟩
  have hadd : ∀ (B : Set (Space n)) (hB : IsBounded B),
      σ.localize hB = μ.localize hB + ν.localize hB := by
    intro B hB
    refine VectorMeasure.ext fun s hs => ?_
    rw [add_apply, hlocal σ B hB s hs, hlocal μ B hB s hs, hlocal ν B hB s hs, hσp, hσn,
      Measure.add_apply, Measure.add_apply, ENNReal.toReal_add (hne μ B s hB).1 (hne ν B s hB).1,
      ENNReal.toReal_add (hne μ B s hB).2 (hne ν B s hB).2]
    ring
  have hterm : ∀ (x : Space n) (r : {r : ℝ // 0 < r}),
      morreyWeight n p r * (σ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r) ≤
        morreyNorm p μ + morreyNorm p ν := by
    intro x r
    have h1 : (σ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r) ≤
        (μ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r) +
          (ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r) := by
      rw [hadd]
      exact VectorMeasure.variation_add_le (ball x r)
    have h2 : morreyWeight n p r *
        (μ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r) ≤ morreyNorm p μ :=
      le_iSup_of_le x (le_iSup_of_le r le_rfl)
    have h3 : morreyWeight n p r *
        (ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r) ≤ morreyNorm p ν :=
      le_iSup_of_le x (le_iSup_of_le r le_rfl)
    calc morreyWeight n p r *
          (σ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)
        ≤ morreyWeight n p r *
          ((μ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r) +
            (ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)) :=
          mul_le_mul_right h1 _
      _ = morreyWeight n p r *
            (μ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r) +
          morreyWeight n p r *
            (ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r) := mul_add _ _ _
      _ ≤ morreyNorm p μ + morreyNorm p ν := add_le_add h2 h3
  have hle : morreyNorm p σ ≤ morreyNorm p μ + morreyNorm p ν :=
    iSup_le fun x => iSup_le fun r => hterm x r
  refine ⟨σ, hadd, ?_, hle, lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hμ, hν⟩)⟩
  intro A B hA hB hAm hAB
  refine VectorMeasure.ext fun s hs => ?_
  rw [VectorMeasure.restrict_apply _ hAm hs, hlocal σ B hB (s ∩ A) (hs.inter hAm),
    hlocal σ A hA s hs, inter_assoc, inter_eq_left.mpr hAB]
