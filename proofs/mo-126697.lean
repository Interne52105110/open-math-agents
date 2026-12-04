import OMAStatements.S_mo_126697
import Mathlib

/-!
A ring homomorphism `f : ZMod p →+* ZMod (p ^ 2)` sends the natural number `p` to itself; it is `0` in
`ZMod p`, so `p = 0` in `ZMod (p ^ 2)`, that is `p ^ 2 ∣ p`, which is impossible for `p ≥ 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_126697.main := by
  rintro p hp ⟨f⟩
  have h : ((p : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [← map_natCast f p, ZMod.natCast_self, map_zero]
  rw [ZMod.natCast_eq_zero_iff] at h
  have h2 : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos h
  have h3 : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp.two_le
  nlinarith [h2, h3, hp.pos]
