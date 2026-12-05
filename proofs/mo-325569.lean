import OMAStatements.S_mo_325569
import Mathlib

/-!
Forward direction: each test diagram gets a cone from the corresponding filtering axiom; for
a pair of parallel 2-cells we whisker successively so that both become equal and invertible.
Backward direction: a cone over each test diagram yields the corresponding filtering axiom.
-/

open CategoryTheory Bicategory in
theorem OMA.solution : type_of% @OMA.S_mo_325569.main := by
  intro C _ _
  constructor
  · rintro ⟨⟨c₀⟩, h2, h3, h4⟩ (_ | _ | _ | _) d
    · exact ⟨⟨d, c₀⟩, rfl⟩
    · obtain ⟨a, b⟩ := d
      obtain ⟨z, ⟨p, q⟩⟩ := h2 a b
      exact ⟨⟨(a, b), ⟨z, p, q⟩⟩, rfl⟩
    · obtain ⟨a, b, f, g⟩ := d
      obtain ⟨z, q, ⟨θ⟩⟩ := h3 a b f g
      exact ⟨⟨⟨a, b, f, g⟩, ⟨z, f ≫ q, q, Iso.refl _, θ.symm⟩⟩, rfl⟩
    · obtain ⟨a, b, f, g, α, β⟩ := d
      obtain ⟨z₀, q₀, h0⟩ := h4 a b f g α β
      obtain ⟨z₁, q₁, ⟨θ⟩⟩ := h3 a z₀ (f ≫ q₀) (g ≫ q₀)
      obtain ⟨z₂, q₂, h2'⟩ := h4 a z₁ ((f ≫ q₀) ≫ q₁) ((g ≫ q₀) ≫ q₁) ((α ▷ q₀) ▷ q₁) θ.hom
      have hiso : IsIso (α ▷ ((q₀ ≫ q₁) ≫ q₂)) := by
        rw [Bicategory.whiskerRight_comp, Bicategory.whiskerRight_comp,
          Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight, h2']
        infer_instance
      have hβ : β ▷ ((q₀ ≫ q₁) ≫ q₂) = α ▷ ((q₀ ≫ q₁) ≫ q₂) := by
        simp only [Bicategory.whiskerRight_comp, h0]
      exact ⟨⟨⟨a, b, f, g, α, β⟩, ⟨z₂, g ≫ ((q₀ ≫ q₁) ≫ q₂), (q₀ ≫ q₁) ≫ q₂,
        asIso (α ▷ ((q₀ ≫ q₁) ≫ q₂)), Iso.refl _, PLift.up ⟨by simp, by rw [hβ]; simp⟩⟩⟩, rfl⟩
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨⟨_, c⟩, -⟩ := h .empty PUnit.unit
      exact ⟨c⟩
    · intro a b
      obtain ⟨⟨d, c⟩, hd⟩ := h .objects (a, b)
      change d = (a, b) at hd
      subst hd
      obtain ⟨z, p, q⟩ := c
      exact ⟨z, ⟨(p, q)⟩⟩
    · intro a b f g
      obtain ⟨⟨d, c⟩, hd⟩ := h .arrows ⟨a, b, f, g⟩
      change d = _ at hd
      subst hd
      obtain ⟨z, _, q, i, j⟩ := c
      exact ⟨z, q, ⟨i ≪≫ j.symm⟩⟩
    · intro a b f g α β
      obtain ⟨⟨d, c⟩, hd⟩ := h .cells ⟨a, b, f, g, α, β⟩
      change d = _ at hd
      subst hd
      obtain ⟨z, _, q, _, j, ⟨⟨h1, h2⟩⟩⟩ := c
      exact ⟨z, q, (cancel_mono j.hom).mp (h1.trans h2.symm)⟩
