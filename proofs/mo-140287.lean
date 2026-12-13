import OMAStatements.S_mo_140287
import Mathlib

/-!
Strict convexity compares each secant through zero strictly with the tangent.
The sign of the denominator determines the direction of the comparison.
-/

theorem OMA.solution : type_of% @OMA.S_mo_140287.main := by
  intro h hc hd h0 x hx
  rcases hx.lt_or_gt with hl | hr
  · have hs := hc.slope_lt_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ 0) hl hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hl), h0] at hs
    linarith
  · have hs := hc.lt_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ x) hr hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hr), h0] at hs
    linarith
