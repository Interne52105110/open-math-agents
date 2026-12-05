import OMAStatements.S_mo_57310
import Mathlib

/-!
Direct computation on points: a is the half-turn, b the quarter-turn about (1/2,1/2),
so a^2, b^4 and (a b)^4 fix every point, and a b^2 translates by (-1,-1), which gives
the orbit of the origin by induction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩ <;> simp [OMA.S_mo_57310.a, pow_succ, Equiv.Perm.mul_apply]
  · ext ⟨x, y⟩ <;> simp [OMA.S_mo_57310.b, pow_succ, Equiv.Perm.mul_apply]
  · ext ⟨x, y⟩ <;> simp [OMA.S_mo_57310.a, OMA.S_mo_57310.b, pow_succ, Equiv.Perm.mul_apply]
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [OMA.S_mo_57310.a, OMA.S_mo_57310.b, pow_succ, Equiv.Perm.mul_apply]
      ring
