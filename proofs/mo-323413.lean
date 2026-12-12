import OMAStatements.S_mo_323413
import Mathlib

/-!
Multiply canonical representatives by m. Congruence scales and cancels by m, and projection kills exactly its multiples.
-/

theorem OMA.solution : type_of% @OMA.S_mo_323413.main := by
  intro n m hn hm
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  let f : ZMod n → ZMod (n * m) := fun x => ↑(m * x.val)
  have hcast (k : ℕ) : f k = ↑(m * k) := by
    unfold f
    rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
    rw [Nat.mul_comm n m]
    exact (Nat.mod_modEq k n).mul_left' m
  let ι : ZMod n →+ ZMod (n * m) := {
    toFun := f
    map_zero' := by simpa using hcast 0
    map_add' := by
      intro x y
      calc
        f (x + y) = f (↑(x.val + y.val)) := by rw [Nat.cast_add, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val]
        _ = f x + f y := by rw [hcast, mul_add, Nat.cast_add] }
  refine ⟨ι, hcast, ?_, ZMod.castHom_surjective _, ?_⟩
  · intro x y e
    change (↑(m * x.val) : ZMod (n * m)) = ↑(m * y.val) at e
    rw [ZMod.natCast_eq_natCast_iff, Nat.mul_comm n m] at e
    have eq := (ZMod.natCast_eq_natCast_iff _ _ n).mpr (Nat.ModEq.mul_left_cancel' hm.ne' e)
    rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at eq
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      change ZMod.castHom (dvd_mul_left m n) (ZMod m) (↑(m * y.val)) = 0
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
      exact dvd_mul_right _ _
    · intro h
      have e := ZMod.natCast_zmod_val x
      rw [Set.mem_ofPred_eq, ← e, map_natCast, ZMod.natCast_eq_zero_iff] at h
      obtain ⟨k, hk⟩ := h
      exact ⟨↑k, (hcast k).trans (by rw [← hk, e])⟩
