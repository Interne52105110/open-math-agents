import OMAStatements.S_mo_234100
import Mathlib

/-!
If (a : ZMod p) = 0 then p divides a, so a positive a is at least p, contradicting a ≤ B < p.
The cast of p is 0 in ZMod p, and 1 is nonzero because p does not divide 1 when p > 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by
  intro p hp
  refine ⟨?_, ZMod.natCast_self p, ?_⟩
  · intro B hB ⟨a, ha1, haB, ha⟩
    have hd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp ha
    have := Nat.le_of_dvd ha1 hd
    omega
  · rw [← Nat.cast_one, Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd Nat.one_pos hd
    omega
