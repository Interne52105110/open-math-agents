import OMAStatements.S_mo_369793
import Mathlib

/-!
Write s = ((a, b), (c, d)). Then step s = s means f a b = a, g c d = b, a = c and b = d;
substituting c = a and d = b gives exactly the three conditions, and conversely.
-/

theorem OMA.solution : type_of% @OMA.S_mo_369793.main := by
  intro X Y f g s
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := s
  simp only [OMA.S_mo_369793.step, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, h1, h2⟩
  · rintro ⟨⟨rfl, rfl⟩, h1, h2⟩
    exact ⟨⟨h1, h2⟩, rfl, rfl⟩
