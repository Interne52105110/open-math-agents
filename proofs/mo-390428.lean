import OMAStatements.S_mo_390428
import Mathlib

/-!
Let `g = i ≫ f`, a monomorphism from the unit. Precomposing the hypothesis with `i` and using
the naturality of the right unitor, the exchange law, the naturality of the left unitor and the
equality of the two unitors on the unit object gives `a ≫ g = g = 𝟙 ≫ g`, hence `a = 𝟙`.
-/

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_390428.main := by
  rintro C _ _ X Y f ⟨i, hi⟩ a h
  have key : i ≫ (ρ_ X).inv ≫ (f ⊗ₘ a) ≫ (ρ_ Y).hom = a ≫ i ≫ f := by
    rw [rightUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def, Category.assoc,
      ← comp_whiskerRight_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
      ← unitors_equal, leftUnitor_naturality_assoc, unitors_equal, Iso.inv_hom_id_assoc]
  have h2 : a ≫ i ≫ f = 𝟙 (𝟙_ C) ≫ i ≫ f := by
    rw [← key, h, Category.id_comp]
  exact (cancel_mono (i ≫ f)).mp h2
