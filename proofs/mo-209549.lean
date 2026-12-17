import OMAStatements.S_mo_209549
import Mathlib

/-!
Use linear isometry laws and compose the inverse group element with the original.
-/

theorem OMA.solution : type_of% @OMA.S_mo_209549.main := by
  intro G X _ _ _ π hm he
  refine ⟨fun g v => (π g).norm_map v, ?_, ?_, fun g _ _ h => (π g).injective h⟩
  · intro g a u v
    rw [map_add, map_smul]
  · intro g v
    rw [← hm, inv_mul_cancel, he]
