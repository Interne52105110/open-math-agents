import OMAStatements.S_mo_312804
import Mathlib

/-!
The object `Under.mk (𝟙 (⊤_ C))` is initial (Mathlib's `Under.mkIdInitial`) and terminal (every map
into it has right component a map into the terminal object). A map from the pointed sphere is a map
out of the coproduct whose left component is forced, so it is determined by its right component.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_312804.main := by
  intro C _ _ _
  refine ⟨⟨fun Y => ⟨⟨⟨(Under.mkIdInitial (X := ⊤_ C)).to Y⟩,
      fun f => (Under.mkIdInitial (X := ⊤_ C)).hom_ext _ _⟩⟩,
    fun Y => ⟨⟨⟨Under.homMk (terminal.from Y.right) (terminal.hom_ext _ _)⟩,
      fun f => Under.UnderMorphism.ext (terminal.hom_ext _ _)⟩⟩⟩, ?_⟩
  refine ⟨fun X =>
    { toFun := fun u => coprod.inr ≫ u.right
      invFun := fun v => Under.homMk (coprod.desc X.hom v) (coprod.inl_desc _ _)
      left_inv := fun u => by
        apply Under.UnderMorphism.ext
        apply coprod.hom_ext
        · exact (coprod.inl_desc _ _).trans (Under.w u).symm
        · exact coprod.inr_desc _ _
      right_inv := fun v => coprod.inr_desc _ _ }, ?_⟩
  intro X Y f u
  exact (Category.assoc _ _ _).symm
