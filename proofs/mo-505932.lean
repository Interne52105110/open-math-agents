import OMAStatements.S_mo_505932
import Mathlib

/-!
Almost everywhere strong measurability is preserved by continuous addition.
-/

theorem OMA.solution : type_of% @OMA.S_mo_505932.main := by
  intro α X _ _ mu f g hf hg
  exact hf.add hg
