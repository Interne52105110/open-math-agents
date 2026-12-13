import OMAStatements.S_mo_350517
import Mathlib

/-!
Correct the primitive by lifting the discrepancy through the section.
The discrepancy is closed, and translation preserves the subgroup condition.
-/

theorem OMA.solution : type_of% @OMA.S_mo_350517.main := by
  intro X Y _ _ d a b F i r aa hi hr sec k w e s de hs hb
  let u := a k s - i (k+1) e
  have hu : a (k+1) u + b (k+1) u = 0 := by
    unfold u
    rw [map_sub, map_sub, aa, hb, ← de, ← hi]
    abel
  let t := e + r (k+1) u
  have dt : d (k+1) t = w := by
    unfold t
    rw [map_add, hr, hu, map_zero, add_zero, de]
  have it : i (k+1) t = a k s := by
    unfold t
    rw [map_add, sec]
    unfold u
    abel
  refine ⟨t, dt, it.symm ▸ hs, it, fun y => ?_⟩
  rw [map_sub, dt, sub_eq_zero, map_sub, it]
  exact and_congr_right fun _ => ⟨fun h => (F _).sub_mem h hs,
    fun h => by simpa using (F _).add_mem h hs⟩
