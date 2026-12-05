import OMAStatements.S_mo_266356
import Mathlib

/-!
The color-0 part is the hypothesis at color 0. At each vertex, take the unique edges of colors 1 and 2;
they differ since their colors differ, and every incident edge of nonzero color has color 1 or 2,
hence is one of them by uniqueness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_266356.main := by
  intro V E incident color h
  refine ⟨fun v => h v 0, fun v => ?_⟩
  obtain ⟨e₁, ⟨h1i, h1c⟩, h1u⟩ := h v 1
  obtain ⟨e₂, ⟨h2i, h2c⟩, h2u⟩ := h v 2
  refine ⟨e₁, e₂, ?_, h1i, h2i, fun e => ⟨?_, ?_⟩⟩
  · intro heq
    rw [heq, h2c] at h1c
    exact absurd h1c (by decide)
  · rintro ⟨hi, hc⟩
    have hc' : color e = 1 ∨ color e = 2 := by
      revert hc
      generalize color e = c
      fin_cases c <;> simp
    rcases hc' with hc' | hc'
    · exact Or.inl (h1u e ⟨hi, hc'⟩)
    · exact Or.inr (h2u e ⟨hi, hc'⟩)
  · rintro (rfl | rfl)
    · exact ⟨h1i, by rw [h1c]; decide⟩
    · exact ⟨h2i, by rw [h2c]; decide⟩
