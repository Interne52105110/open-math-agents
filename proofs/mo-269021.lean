import OMAStatements.S_mo_269021
import Mathlib

/-!
Direct computation: the rotation by (3/5, 4/5) preserves x^2 + y^2 (ring), maps (5k, 0)
to (3k, 4k), 9 + 16 = 25, and (3k, 4k) ≠ (5k, 0) because 4k ≠ 0 for k > 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  refine ⟨fun x y => by rw [OMA.S_mo_269021.rot]; ring, fun k hk => ⟨?_, by ring, ?_⟩⟩
  · rw [OMA.S_mo_269021.rot, Prod.mk.injEq]
    constructor <;> ring
  · intro h
    have h2 : (4 * k : ℝ) = 0 := congrArg Prod.snd h
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    linarith
