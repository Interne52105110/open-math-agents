import OMAStatements.S_mo_311826
import Mathlib

/-!
An additive map f from a finite group to the integers satisfies f 1 = 0 and
f (g ^ n) = n * f g. Taking n = orderOf g > 0 gives orderOf g * f g = 0, so f g = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_311826.main := by
  intro G _ _ f hf g
  have h1 : f 1 = 0 := by simpa using hf 1 1
  have hp : ∀ n : ℕ, f (g ^ n) = n * f g := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ, hf, ih]
      push_cast
      ring
  have h := hp (orderOf g)
  rw [pow_orderOf_eq_one, h1] at h
  have hpos : 0 < orderOf g := orderOf_pos g
  exact (mul_eq_zero.1 h.symm).resolve_left (by exact_mod_cast hpos.ne')
