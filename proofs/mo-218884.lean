import OMAStatements.S_mo_218884
import Mathlib

/-!
Restrict the cover to the horizontal diameter. Subadditivity of Lebesgue
measure bounds its length by the sum of the interval lengths.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_218884.main := by
  intro n r a b hr hab cover
  have sub : Icc (-r) r ⊆ ⋃ i, Icc (a i) (b i) := by
    intro x hx
    apply mem_iUnion.mpr
    exact cover x 0 (by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)])
  have h := (measure_mono (μ := volume) sub).trans
    (measure_iUnion_fintype_le (μ := volume) (fun i => Icc (a i) (b i)))
  simp only [Real.volume_Icc] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hab i))] at h
  have hs : 0 ≤ ∑ i, (b i - a i) := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hab i)
  linarith [(ENNReal.ofReal_le_ofReal_iff hs).mp h]
