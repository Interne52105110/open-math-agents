import OMAStatements.S_mo_140595
import Mathlib

/-!
The filter at infinity on the naturals is nontrivial, so Hausdorff limits are unique.
-/

theorem OMA.solution : type_of% @OMA.S_mo_140595.main := by
  intro X _ _ f a b ha hb
  exact tendsto_nhds_unique ha hb
