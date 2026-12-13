import OMAStatements.S_mo_352596
import Mathlib

/-!
At a quarter turn the first cosine and second sine vanish, leaving a multiple of ab.
When a coefficient vanishes, expansion gives the identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_352596.main := by
  intro a b
  constructor
  · intro h
    specialize h (Real.pi / 2)
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi_div_two,
      Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi] at h
    apply mul_eq_zero.mp
    linarith
  · rintro (rfl | rfl) x <;> ring
