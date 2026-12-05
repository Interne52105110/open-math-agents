import OMAStatements.S_mo_337620
import Mathlib

/-!
If `b d d = -1` then `transform d = d + (-1) • d = 0`, and `transform 0 = 0` as well, so the map
is not injective when `d ≠ 0`. If `b d d = -2` then `transform d = d + (-2) • d = -d`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337620.main := by
  intro V _ b d
  have h1 : b d d = -1 → OMA.S_mo_337620.transform b d d = 0 := fun h => by
    simp only [OMA.S_mo_337620.transform, h, neg_one_zsmul, add_neg_cancel]
  refine ⟨fun hd h => ⟨h1 h, fun hinj => hd (hinj ?_)⟩, fun h => ?_⟩
  · rw [h1 h]
    simp [OMA.S_mo_337620.transform]
  · rw [OMA.S_mo_337620.transform, h]
    abel
