import OMAStatements.S_mo_194106
import Mathlib

/-!
The first part is the free-forgetful adjunction `AddCommGrpCat.adj`. For the second part take
the Dold-Kan equivalence for the abelian category of abelian groups; the required adjunction is
the degreewise free-forgetful adjunction (whiskered) composed with the adjunction of the
equivalence.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_194106.main := by
  refine ⟨⟨AddCommGrpCat.adj⟩, CategoryTheory.Abelian.DoldKan.equivalence, ⟨?_⟩⟩
  exact (AddCommGrpCat.adj.whiskerRight SimplexCategoryᵒᵖ).comp
    CategoryTheory.Abelian.DoldKan.equivalence.toAdjunction
