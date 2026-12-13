import OMAStatements.S_mo_320675
import Mathlib

/-!
Apply the injective change of variables formula on the given set.
Strict positivity detects null sets, and Tonelli gives the iterated integral.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_320675.main := by
  constructor
  · intro k U p D hi hd hn A hA hU
    have d : ∀ x ∈ A, HasFDerivWithinAt p (D x) A x :=
      fun x hx => (hd x (hU hx)).hasFDerivWithinAt
    have pos := fun x hx => abs_pos.mpr (hn x (hU hx))
    have eq := lintegral_abs_det_fderiv_eq_addHaar_image volume hA d (hi.mono hU)
    refine ⟨pos, eq.symm, ?_⟩
    rw [← eq, setLIntegral_eq_zero_iff' hA (aemeasurable_ofReal_abs_det_fderivWithin volume hA d)]
    constructor
    · intro h
      have hh : ∀ᵐ x ∂volume, x ∉ A :=
        h.mono fun x hx ha => (ENNReal.ofReal_pos.mpr (pos x ha)).ne' (hx ha)
      exact measure_eq_zero_iff_ae_notMem.mpr hh
    · intro h
      have hh : ∀ᵐ x ∂volume, x ∉ A := measure_eq_zero_iff_ae_notMem.mp h
      exact hh.mono fun _ hx ha => (hx ha).elim
  · intro k l U p D hi hd hn A hA hU
    have d : ∀ x ∈ A, HasFDerivWithinAt p (D x) A x :=
      fun x hx => (hd x (hU hx)).hasFDerivWithinAt
    refine ⟨fun x hx => abs_pos.mpr (hn x (hU hx)), ?_⟩
    have : Measure.IsAddHaarMeasure
        ((volume : Measure (Fin k → ℝ)).prod (volume : Measure (Fin l → ℝ))) :=
      Measure.prod.instIsAddHaarMeasure volume volume
    have eq := lintegral_abs_det_fderiv_eq_addHaar_image
      (volume.prod volume) hA d (hi.mono hU)
    refine eq.symm.trans ?_
    rw [← lintegral_indicator hA]
    exact lintegral_prod _ ((aemeasurable_indicator_iff hA).mpr
      (aemeasurable_ofReal_abs_det_fderivWithin (volume.prod volume) hA d))
