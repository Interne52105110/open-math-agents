import OMAStatements.S_mo_336539
import Mathlib

/-! A functor that preserves pullbacks sends each Segal pullback square of `X` to a pullback square,
and the squares of `X ⋙ F` are exactly these images. -/

theorem OMA.solution : type_of% @OMA.S_mo_336539.main := by
  intro C D _ _ F _ X hX n
  exact (hX n).map F
