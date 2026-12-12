import OMAStatements.S_mo_440213
import Mathlib

/-!
Inversion exchanges the factors. At a zero of Q the inverted value need not vanish.
-/

open OMA.S_mo_440213 in
theorem OMA.solution : type_of% @OMA.S_mo_440213.main := by
  constructor
  · intro L M _ _
    simp [P, mul_comm]
  · rintro ⟨c, a, b, h⟩
    have e := h (-4/3) 2 (by norm_num) (by norm_num)
    norm_num [Q] at e
