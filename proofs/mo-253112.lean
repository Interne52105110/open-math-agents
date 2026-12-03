import OMAStatements.S_mo_253112
import Mathlib

/-!
For signs `s, t` the energy is `a + d + (b + c) s t`, where `s t = ± 1`. So it is at most
`a + d + |b + c|`, with equality for `s = 1` and `t` the sign of `b + c`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_253112.main := by
  intro a b c d
  have h1 := le_abs_self (b + c)
  have h2 := neg_abs_le (b + c)
  constructor
  · rintro s t (rfl | rfl) (rfl | rfl) <;> unfold OMA.S_mo_253112.energy <;> linarith
  · by_cases h : 0 ≤ b + c
    · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
      unfold OMA.S_mo_253112.energy
      rw [abs_of_nonneg h]
      ring
    · refine ⟨1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
      unfold OMA.S_mo_253112.energy
      rw [abs_of_neg (not_le.mp h)]
      ring
