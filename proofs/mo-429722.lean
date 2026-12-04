import OMAStatements.S_mo_429722
import Mathlib

/-!
Dual-number composition is `(f₁ ≫ g₁, f₂ ≫ g₁ + f₁ ≫ g₂)`; associativity and the unit laws follow from the
bilinearity of composition. A section of the first projection is `f ↦ (f, d f)` with `d` its second
component, and the section axioms for it are exactly additivity, `d 0 = 0` and the Leibniz rule (the rule
`d (𝟙 X) = 0` follows from Leibniz applied to `𝟙 X ≫ 𝟙 X`).
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_429722.main := by
  intro C _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W X Y Z f g h
    have e1 : (f.1 ≫ g.1) ≫ h.1 = f.1 ≫ (g.1 ≫ h.1) := Category.assoc _ _ _
    have e2 : (f.2 ≫ g.1 + f.1 ≫ g.2) ≫ h.1 + (f.1 ≫ g.1) ≫ h.2 =
        f.2 ≫ (g.1 ≫ h.1) + f.1 ≫ (g.2 ≫ h.1 + g.1 ≫ h.2) := by
      rw [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc, Category.assoc,
        add_assoc]
    exact Prod.ext e1 e2
  · intro X Y f
    have e0 : 𝟙 X ≫ f.1 = f.1 := Category.id_comp _
    have e1 : (0 : X ⟶ X) ≫ f.1 + 𝟙 X ≫ f.2 = f.2 := by simp
    have e2 : f.1 ≫ 𝟙 Y = f.1 := Category.comp_id _
    have e3 : f.2 ≫ 𝟙 Y + f.1 ≫ (0 : Y ⟶ Y) = f.2 := by simp
    exact ⟨Prod.ext e0 e1, Prod.ext e2 e3⟩
  · intro d
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hid : ∀ X : C, d (𝟙 X) = 0 := by
        intro X
        have h := h3 (𝟙 X) (𝟙 X)
        rw [Category.comp_id, Category.comp_id, Category.id_comp] at h
        have h' : d (𝟙 X) + 0 = d (𝟙 X) + d (𝟙 X) := by
          rw [add_zero]
          exact h
        exact (add_left_cancel h').symm
      exact ⟨fun f => rfl, fun f g => Prod.ext rfl (h1 f g), fun X Y => Prod.ext rfl (h2 X Y),
        fun X => Prod.ext rfl (hid X), fun f g => Prod.ext rfl (h3 f g)⟩
    · rintro ⟨-, k2, k3, -, k5⟩
      exact ⟨fun f g => (congrArg Prod.snd (k2 f g) :
          (f + g, d (f + g)).2 = ((f, d f) + (g, d g)).2),
        fun X Y => (congrArg Prod.snd (k3 X Y) :
          ((0 : X ⟶ Y), d (0 : X ⟶ Y)).2 = (0 : (X ⟶ Y) × (X ⟶ Y)).2),
        fun f g => (congrArg Prod.snd (k5 f g) :
          (f ≫ g, d (f ≫ g)).2 = (OMA.S_mo_429722.dualComp (f, d f) (g, d g)).2)⟩
  · intro s hs
    obtain ⟨k1, k2, k3, -, k5⟩ := hs
    refine ⟨fun f => (s f).2, ⟨⟨fun f g => (congrArg Prod.snd (k2 f g) :
        (s (f + g)).2 = (s f + s g).2),
      fun X Y => (congrArg Prod.snd (k3 X Y) :
        (s (0 : X ⟶ Y)).2 = (0 : (X ⟶ Y) × (X ⟶ Y)).2), fun f g => ?_⟩,
      fun f => Prod.ext (k1 f) rfl⟩, ?_⟩
    · have h : (s (f ≫ g)).2 = (s f).2 ≫ (s g).1 + (s f).1 ≫ (s g).2 :=
        congrArg Prod.snd (k5 f g)
      rw [k1 f, k1 g] at h
      exact h
    · intro d' hd'
      funext X Y f
      exact (congrArg Prod.snd (hd'.2 f)).symm
