import OMAStatements.S_mo_446144
import Mathlib

/-!
Nonnegativity forces both summands to vanish when their sum does.
For products the two extra cross terms are nonnegative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_446144.main := by
  intro R _ f g hf hg
  obtain ⟨fp, fz, fa, fm⟩ := hf
  obtain ⟨gp, gz, ga, gm⟩ := hg
  refine ⟨fun x => add_nonneg (fp x) (gp x), ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro h
      exact (fz x).mp (by linarith [fp x, gp x])
    · rintro rfl
      change f 0 + g 0 = 0
      rw [(fz 0).mpr rfl, (gz 0).mpr rfl, add_zero]
  · intro x y
    linarith [fa x y, ga x y]
  · intro x y
    linarith [fm x y, gm x y, mul_nonneg (fp x) (gp y), mul_nonneg (gp x) (fp y)]
