import OMAStatements.S_mo_70319
import Mathlib

/-!
Subtract the offset in the additive group. Euler’s theorem reduces the exponent products modulo the totient. Modulo 77 the eleventh power interchanges 2 and 46.
-/

theorem OMA.solution : type_of% @OMA.S_mo_70319.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ a b c
    exact ⟨a - c, b - c, by abel, by abel⟩
  · intro n _ c a b e d f g h k ha hb
    constructor
    · rw [← ha, ← pow_mul, pow_eq_pow_of_modEq h (ZMod.pow_totient a), pow_one]
    · rw [← hb, ← pow_mul, pow_eq_pow_of_modEq k (ZMod.pow_totient b), pow_one]
  · let a : (ZMod 77)ˣ := ⟨2, 39, by decide, by decide⟩
    let b : (ZMod 77)ˣ := ⟨46, 72, by decide, by decide⟩
    refine ⟨a, a, b, 1, 1, 11, 11, ?_, ?_, ?_, pow_one _, ?_, pow_one _, ?_⟩
    · exact fun h => (by decide : (2 : ZMod 77) ≠ 46) (congrArg Units.val h)
    · exact Nat.ModEq.refl _
    · decide
    · apply Units.ext
      change (46 : ZMod 77) ^ 11 = 2
      decide +kernel
    · apply Units.ext
      change (2 : ZMod 77) ^ 11 = 46
      decide +kernel
