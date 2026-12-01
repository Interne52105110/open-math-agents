import OMAStatements.S_mo_59638
import Mathlib

/-!
Algebraic numbers are countable (`Algebraic.countable`) and Liouville numbers are transcendental.
-/

theorem OMA.solution : type_of% @OMA.S_mo_59638.main :=
  ⟨Algebraic.countable ℤ ℝ, transcendental_liouvilleNumber (by norm_num)⟩
