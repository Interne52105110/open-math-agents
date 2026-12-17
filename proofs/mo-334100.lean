import OMAStatements.S_mo_334100
import Mathlib

/-!
Use the local inverse supplied by the strict inverse function theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334100.main := by
  intro E F _ _ _ _ _ _ f e a h
  exact ⟨h.localInverse f e a, h.localInverse_apply_image, h.eventually_left_inverse,
    h.eventually_right_inverse, h.to_localInverse⟩
