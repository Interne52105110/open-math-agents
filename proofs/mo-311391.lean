import OMAStatements.S_mo_311391
import Mathlib

/-!
Apply the homological functor to the opposite cone triangle.
A kernel element factors through the shifted first term, whose maps
to the degree-zero structure sheaf vanish by the standard t-structure.
-/

open OMA.S_mo_311391 AlgebraicGeometry CategoryTheory Opposite Pretriangulated CategoryTheory.Pretriangulated.Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_311391.main := by
  intro C Y f A B d
  let _ : HasDerivedCategory C.Modules := HasDerivedCategory.standard C.Modules
  intro T U F
  have ht : T ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished _
  have hu : U ∈ distTriang _ := op_distinguished T ht
  refine ⟨ht, ?_, fun n => F.homologySequenceComposableArrows₅_exact U hu n (n+1) rfl⟩
  let O := (DerivedCategory.singleFunctor C.Modules 0).obj (SheafOfModules.unit C.ringCatSheaf)
  have hm : Mono (F.map U.mor₁) := by
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    change Function.Injective (fun x : T.obj₃ ⟶ O => T.mor₂ ≫ x)
    intro x y he
    have hz : T.mor₂ ≫ (x-y) = 0 := by
      rw [Preadditive.comp_sub, sub_eq_zero]
      exact he
    obtain ⟨g,hg⟩ := T.yoneda_exact₃ ht (x-y) hz
    have h₀ : T.obj₁.IsLE 0 := by
      change ((DerivedCategory.singleFunctor C.Modules 0).obj
        ((Scheme.Modules.pullback f).obj A)).IsLE 0
      infer_instance
    have h₁ := DerivedCategory.TStructure.t.isLE_shift T.obj₁ 0 1 (-1)
    have ge (X : C.Modules) : ((DerivedCategory.singleFunctor C.Modules 0).obj X).IsGE 0 := by
      infer_instance
    have h₂ : O.IsGE 0 := ge _
    have eg : g = 0 := DerivedCategory.TStructure.t.zero g (-1) 0
    rw [eg, Limits.comp_zero] at hg
    exact sub_eq_zero.mp hg
  have hcomp : Mono ((F.shift (0 : ℤ)).map U.mor₁ ≫ (F.isoShiftZero ℤ).hom.app U.obj₂) := by
    rw [(F.isoShiftZero ℤ).hom.naturality]
    infer_instance
  exact mono_of_mono _ ((F.isoShiftZero ℤ).hom.app U.obj₂)
