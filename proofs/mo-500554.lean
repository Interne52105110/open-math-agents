import OMAStatements.S_mo_500554
import Mathlib

/-!
Each component of the whiskered counit is the counit at an object of the form `R a`, which is a
coequalizer map by hypothesis and hence an epimorphism. A natural transformation whose components
are all epimorphisms is an epimorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_500554.main := by
  intro A B C _ _ _ _ R U F F' adj _ h
  have hc : ∀ a : A, CategoryTheory.Epi ((CategoryTheory.Functor.whiskerLeft R adj.counit).app a) :=
    fun a => CategoryTheory.Limits.epi_of_isColimit_cofork (h (R.obj a))
  exact CategoryTheory.NatTrans.epi_of_epi_app _
