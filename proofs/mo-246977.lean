import OMAStatements.S_mo_246977
import Mathlib

/-!
The Dirichlet convolution of two multiplicative arithmetic functions is multiplicative:
this is `ArithmeticFunction.IsMultiplicative.mul` in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_246977.main := by
  intro R _ f g hf hg
  exact hf.mul hg
