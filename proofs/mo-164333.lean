import OMAStatements.S_mo_164333
import Mathlib

/-!
An additive map agrees with `x ↦ x * f 1` on the naturals, which are dense in `ℤ_[2]`, so by
continuity `f x = x * f 1` everywhere. Then `u := f 1` satisfies `u ^ 3 = 1`, i.e.
`(u - 1) * (u ^ 2 + u + 1) = 0`, and `u ^ 2 + u + 1` is nonzero since its image in `ZMod 2`
is `1`. Hence `u = 1` and `f` is the identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_164333.main := by
  intro f hf hf3 x
  have hnat : ∀ n : ℕ, f n = (n : ℤ_[2]) * f 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, map_add, ih, add_mul, one_mul]
  have hlin : ∀ y, f y = y * f 1 := by
    have := PadicInt.denseRange_natCast.equalizer (g := fun y => f y) (h := fun y => y * f 1)
      hf (continuous_id.mul continuous_const) (funext fun n => hnat n)
    intro y
    exact congr_fun this y
  have hu3 : f 1 ^ 3 = 1 := by
    have h := hf3 1
    rw [hlin (f (f 1)), hlin (f 1)] at h
    linear_combination h
  have hne : f 1 ^ 2 + f 1 + 1 ≠ 0 := by
    intro h
    have h2 := congrArg PadicInt.toZMod h
    rw [map_add, map_add, map_pow, map_one PadicInt.toZMod, map_zero] at h2
    exact (by decide : ∀ t : ZMod 2, t ^ 2 + t + 1 ≠ 0) _ h2
  have hu : f 1 = 1 := by
    have hp : (f 1 - 1) * (f 1 ^ 2 + f 1 + 1) = 0 := by linear_combination hu3
    rcases mul_eq_zero.mp hp with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hne
  rw [hlin x, hu, mul_one]
