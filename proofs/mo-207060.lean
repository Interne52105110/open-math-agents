import OMAStatements.S_mo_207060
import Mathlib

/-! Subtracting the two hypotheses gives `ω × p - ω × q = 0`, that is `ω × (p - q) = 0` by
linearity; and a vanishing cross product excludes linear independence
(`crossProduct_ne_zero_iff_linearIndependent`). -/

theorem OMA.solution : type_of% @OMA.S_mo_207060.main := by
  intro v ω p q _ hp hq
  have h : crossProduct ω (p - q) = 0 := by
    have e : crossProduct ω p - crossProduct ω q =
        (v + crossProduct ω p) - (v + crossProduct ω q) := by abel
    rw [map_sub, e, hp, hq, sub_zero]
  exact ⟨h, fun hli => (crossProduct_ne_zero_iff_linearIndependent.2 hli) h⟩
