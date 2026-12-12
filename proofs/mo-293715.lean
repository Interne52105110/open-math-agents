import OMAStatements.S_mo_293715
import Mathlib

/-!
Lift the pair with second coordinate one and use injectivity for the other inverse law. Conversely multiply on the left by an inverse.
-/

open OMA.S_mo_293715 in
theorem OMA.solution : type_of% @OMA.S_mo_293715.main := by
  intro M _
  constructor
  · rintro ⟨hi, hs⟩ x
    obtain ⟨⟨a, b⟩, h⟩ := hs (x, 1)
    simp only [shear, Prod.mk.injEq] at h
    obtain ⟨rfl, hab⟩ := h
    suffices he : shear (a, b * a) = shear (a, 1) from ⟨b, hab, congrArg Prod.snd (hi he)⟩
    simp [shear, ← mul_assoc, hab]
  · intro h
    constructor
    · rintro ⟨a, b⟩ ⟨c, d⟩ e
      simp only [shear, Prod.mk.injEq] at e
      obtain ⟨rfl, he⟩ := e
      obtain ⟨y, _, hy⟩ := h a
      have hb := congrArg (y * ·) he
      rw [← mul_assoc, ← mul_assoc, hy, one_mul, one_mul] at hb
      rw [hb]
    · rintro ⟨a, b⟩
      obtain ⟨y, hy, _⟩ := h a
      exact ⟨(a, y * b), by simp [shear, ← mul_assoc, hy]⟩
