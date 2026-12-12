import OMAStatements.S_mo_499519
import Mathlib

/-!
The mapped splitting supplies the universal lift by postcomposition with the projection and the universal descent by precomposition with the inclusion.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_499519.main := by
  intro C D _ _ X Y e i p hi hp F
  have h₁ : F.map i ≫ F.map p = 𝟙 _ := by rw [← F.map_comp, hi, F.map_id]
  have h₂ : F.map p ≫ F.map i = F.map e := by rw [← F.map_comp, hp]
  constructor
  · refine ⟨(isLimitMapConeForkEquiv F _).symm ?_⟩
    refine Fork.IsLimit.mk _ (fun s => s.ι ≫ F.map p) ?_ ?_
    · intro s
      change (s.ι ≫ F.map p) ≫ F.map i = s.ι
      rw [Category.assoc, h₂, s.condition]
      simp only [F.map_id, Category.comp_id]
    · intro s m hm
      change m ≫ F.map i = s.ι at hm
      rw [← hm, Category.assoc m, h₁]
      exact (Category.comp_id m).symm
  · refine ⟨(isColimitMapCoconeCoforkEquiv F _).symm ?_⟩
    refine Cofork.IsColimit.mk _ (fun s => F.map i ≫ s.π) ?_ ?_
    · intro s
      change F.map p ≫ F.map i ≫ s.π = s.π
      rw [← Category.assoc, h₂, s.condition]
      simp only [F.map_id, Category.id_comp]
    · intro s m hm
      change F.map p ≫ m = s.π at hm
      rw [← hm, ← Category.assoc (F.map i), h₁]
      exact (Category.id_comp m).symm
