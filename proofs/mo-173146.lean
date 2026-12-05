import OMAStatements.S_mo_173146
import Mathlib

/-!
Mathlib's `isHomeomorph_iff_continuous_bijective` says exactly that, from a compact space to a
Hausdorff space, a map is a homeomorphism iff it is a continuous bijection.
-/

theorem OMA.solution : type_of% @OMA.S_mo_173146.main := by
  intro X Y _ _ _ _ f hc hb
  exact isHomeomorph_iff_continuous_bijective.2 ⟨hc, hb⟩
