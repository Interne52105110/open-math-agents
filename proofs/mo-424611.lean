import OMAStatements.S_mo_424611
import Mathlib

/-!
Choose `s, t` with `τ s ≠ τ t`. If the counts at times `τ s` and `τ t` agreed almost surely, the
events of no arrival up to these two times would have the same probability, that is
`exp (-rate * τ s) = exp (-rate * τ t)`, which forces `τ s = τ t`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424611.main := by
  intro Ω _ μ rate hrate initial arrivals law τ hτ h
  obtain ⟨s, t, hst⟩ := hτ
  have hset : Filter.EventuallyEq (MeasureTheory.ae μ) {ω | arrivals ω (τ s) = 0}
      {ω | arrivals ω (τ t) = 0} := by
    rw [Filter.eventuallyEq_set]
    filter_upwards [h] with ω hω
    have h1 : arrivals ω (τ s) = arrivals ω (τ t) := Nat.add_left_cancel (hω s t)
    show arrivals ω (τ s) = 0 ↔ arrivals ω (τ t) = 0
    rw [h1]
  have hmeas := MeasureTheory.measure_congr hset
  rw [law, law] at hmeas
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at hmeas
  rw [ENNReal.ofReal_eq_ofReal_iff (Real.exp_nonneg _) (Real.exp_nonneg _)] at hmeas
  have h3 := neg_injective (Real.exp_injective hmeas)
  exact hst (NNReal.coe_injective (mul_left_cancel₀ hrate.ne' h3))
