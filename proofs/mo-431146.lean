import OMAStatements.S_mo_431146
import Mathlib

/-!
The compactification is projective, so the compact Hausdorff criterion applies.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431146.main := by
  intro X _ _
  exact CompactT2.projective_iff_extremallyDisconnected.mp StoneCech.projective
