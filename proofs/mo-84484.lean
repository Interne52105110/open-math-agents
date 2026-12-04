import OMAStatements.S_mo_84484
import Mathlib

/-!
Suppose such an `A` exists, with query set `P`. The zero function gives `|A 0| ≤ ε`. The function
equal to `0` on `P` and to `3 ε` elsewhere agrees with `0` on `P`, so `A` returns `A 0` on it, but it
equals the constant `3 ε` almost everywhere (a finite set is null), so its integral over the unit
square is `3 ε`. Hence `3 ε ≤ 2 ε`, a contradiction.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_84484.main := by
  classical
  intro ε hε ⟨A, ⟨P, ha⟩, hb⟩
  have hQ : volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    simp
  have h0 := hb 0 integrableOn_zero
  simp only [Pi.zero_apply, integral_zero, zero_sub, abs_neg] at h0
  let f₁ : ℝ × ℝ → ℝ := fun x => if x ∈ P then 0 else 3 * ε
  have hA : A f₁ = A 0 := ha f₁ (fun p hp => by simp [f₁, hp])
  have hae : f₁ =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)]
      fun _ => 3 * ε := by
    refine ae_restrict_of_ae ?_
    refine ae_iff.mpr (measure_mono_null ?_ (P.finite_toSet.measure_zero volume))
    intro x hx
    by_contra h
    exact hx (if_neg h)
  have hint : IntegrableOn f₁ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (integrableOn_const (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (μ := volume)
      (C := 3 * ε) (by rw [hQ]; exact ENNReal.one_ne_top)).congr hae.symm
  have h1 := hb f₁ hint
  rw [integral_congr_ae hae, setIntegral_const, measureReal_def, hQ, hA] at h1
  simp only [ENNReal.toReal_one, one_smul] at h1
  have h2 := abs_le.mp h1
  have h3 := abs_le.mp h0
  linarith
