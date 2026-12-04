import OMAStatements.S_mo_334241
import Mathlib

/-!
An element `x` of `I` vanishes modulo `(h)` exactly when `x = y * h` for some `y`, and then
`y * h ∈ I` says that `y` lies in the colon ideal `(I : h)`. Conversely, for `y ∈ (I : h)` the
element `h * y` lies in `I` and in `(h)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334241.main := by
  intro R _ I h
  ext x
  constructor
  · rintro ⟨hxI, hx0⟩
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hx0
    obtain ⟨y, rfl⟩ := hx0
    refine ⟨y, ?_, mul_comm y h⟩
    rw [Submodule.mem_colon_singleton]
    exact hxI
  · rintro ⟨y, hy, rfl⟩
    rw [Submodule.mem_colon_singleton] at hy
    refine ⟨?_, ?_⟩
    · rw [mul_comm]
      exact hy
    · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
      exact ⟨y, mul_comm y h⟩
