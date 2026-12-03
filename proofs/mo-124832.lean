import OMAStatements.S_mo_124832
import Mathlib

/-!
Everything is in Mathlib: `Functor.lanAdjunction` and `Functor.ranAdjunction` give the two
adjunctions, and `Functor.leftKanExtensionObjIsoColimit` and `Functor.ranObjObjIsoLimit` give
the pointwise formulas (the functor `F.lan` sends `H` to `F.leftKanExtension H`).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor in
theorem OMA.solution : type_of% @OMA.S_mo_124832.main := by
  intro C D E _ _ _ F _ _
  exact ⟨⟨F.lanAdjunction C⟩, ⟨F.ranAdjunction C⟩,
    fun H X => ⟨F.leftKanExtensionObjIsoColimit H X⟩,
    fun H X => ⟨F.ranObjObjIsoLimit H X⟩⟩
