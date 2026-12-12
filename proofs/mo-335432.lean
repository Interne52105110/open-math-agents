import OMAStatements.S_mo_335432
import Mathlib

/-!
The vertical dilation rescales area by a strict contraction.
The complement of a null set has full measure.
-/

open OMA.S_mo_335432 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_335432.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t a b p
    simp [affineMonodromy, verticalFlow, mul_left_comm]
  · intro t p hp
    simp only [hypAreaDensity, verticalFlow, Real.exp_neg, zpow_neg, zpow_ofNat]
    field_simp
  · rintro X _ μ E t hpos hfin hE ht ⟨φ, he, hm⟩
    have hc : μ Eᶜ = μ Set.univ := by
      simpa [hE] using measure_add_measure_compl₀ (NullMeasurableSet.of_null hE)
    rw [he, hc] at hm
    have hlt : ENNReal.ofReal (Real.exp (-t)) < 1 := by
      rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]
      exact neg_neg_of_pos ht
    have h := ENNReal.mul_lt_mul_right hpos.ne' hfin.ne hlt
    rw [mul_one, mul_comm] at h
    exact h.ne hm.symm
