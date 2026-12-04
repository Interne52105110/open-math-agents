import OMAStatements.S_mo_409999
import Mathlib

/-!
Take `X = G`. For a natural endomorphism `z` of the identity functor write `z.app G = a • 𝟙 G`.
For every `h : G ⟶ X`, naturality gives `h ≫ z.app X = z.app G ≫ h = a • h = h ≫ (a • 𝟙 X)`,
so `z.app X = a • 𝟙 X` because `G` separates morphisms. Hence `z` is the scalar transformation
`a`, and `χ z = a`.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_409999.main := by
  intro k _ C _ _ _ G hG hsep hend χ hχ
  refine ⟨G, hG, fun z => ?_⟩
  obtain ⟨a, ha⟩ := hend (z.app G)
  have hz : z = OMA.S_mo_409999.scalar a := by
    ext X
    refine hsep X X (z.app X) ((OMA.S_mo_409999.scalar a).app X) fun h => ?_
    have hn : h ≫ z.app X = z.app G ≫ h := z.naturality h
    rw [hn, ha]
    show (a • 𝟙 G) ≫ h = h ≫ (a • 𝟙 X)
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  rw [ha, hz, hχ]
