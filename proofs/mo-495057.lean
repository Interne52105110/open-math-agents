import OMAStatements.S_mo_495057
import Mathlib

/-!
Transport membership across the equality of images and use extensionality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_495057.main := by
  intro M mem j ext h x y e
  apply ext
  intro z
  rw [h z x, h z y, e]
