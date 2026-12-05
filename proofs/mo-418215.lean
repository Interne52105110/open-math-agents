import OMAStatements.S_mo_418215
import Mathlib

/-!
Swap the two integrals (Tonelli). For each y in A, the set ball y r minus A lies in the
thickening minus A, the kernel is at least f r there, and its volume is at least
vol (ball 0 r) - vol A. Integrating this pointwise bound over A gives the claim.
-/

open MeasureTheory Metric Set in
theorem OMA.solution : type_of% @OMA.S_mo_418215.main := by
  intro d _ A hA _ ε r _ hrε f hf
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      f (dist p.1 p.2)) := hf.measurable.comp measurable_dist
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (thickening ε A \ A))
    (ν := volume.restrict A) (f := fun x y => f (dist x y)) hmeas.aemeasurable
  have step2 : ∀ y ∈ A, f r * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) r) - volume A) ≤
      ∫⁻ x in thickening ε A \ A, f (dist x y) := by
    intro y hy
    calc f r * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) r) - volume A)
        = f r * (volume (ball y r) - volume A) := by
          rw [Measure.addHaar_ball_center volume y r]
      _ ≤ f r * volume (ball y r \ A) := by
          gcongr
          exact le_measure_sdiff
      _ = ∫⁻ _ in ball y r \ A, f r := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in ball y r \ A, f (dist x y) :=
          setLIntegral_mono' (measurableSet_ball.diff hA)
            (fun x hx => hf (le_of_lt (mem_ball.mp hx.1)))
      _ ≤ ∫⁻ x in thickening ε A \ A, f (dist x y) :=
          lintegral_mono_set (fun x hx =>
            ⟨mem_thickening_iff.mpr ⟨y, hy, lt_of_lt_of_le (mem_ball.mp hx.1) hrε⟩, hx.2⟩)
  calc (f r * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) r) - volume A)) * volume A
      = ∫⁻ _ in A, f r * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) r) - volume A) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in A, ∫⁻ x in thickening ε A \ A, f (dist x y) := setLIntegral_mono' hA step2
    _ = ∫⁻ x in thickening ε A \ A, ∫⁻ y in A, f (dist x y) := hswap.symm
