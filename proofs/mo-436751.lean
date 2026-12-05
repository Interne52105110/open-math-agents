import OMAStatements.S_mo_436751
import Mathlib

/-!
This is the Schroeder-Bernstein theorem, `Function.Embedding.schroeder_bernstein` in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_436751.main := by
  intro α β f g hf hg
  exact Function.Embedding.schroeder_bernstein hf hg
