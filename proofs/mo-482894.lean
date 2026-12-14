import OMAStatements.S_mo_482894
import Mathlib

/-!
Realize every finite vertex set by distinct standard basis vectors.
Affine independence of the full range ensures that convex hulls meet in the common face.
-/

open OMA.S_mo_482894 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482894.main) := by
  rintro ⟨V,W,_,_,_,_,K,L,_,_,hn⟩
  classical
  apply hn
  let d := Fintype.card W
  let e : W ≃ Fin d := Fintype.equivFin W
  let b := Pi.basisFun ℝ (Fin d)
  let f : W → Fin d → ℝ := fun w => b (e w)
  have hi : AffineIndependent ℝ f :=
    (b.linearIndependent.comp e e.injective).affineIndependent
  refine ⟨d,f,hi.injective,?_,?_⟩
  · intro s _
    exact hi.comp_embedding (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ W)
  · intro s _ t _
    rw [Finset.coe_inter, Set.image_inter hi.injective]
    let U := Finset.univ.image f
    have hu : (U : Set (Fin d → ℝ)) = Set.range f := by simp [U]
    have ha : AffineIndependent ℝ (fun x : (U : Set (Fin d → ℝ)) => x.val) := by
      rw [hu]
      exact hi.range
    have sub (a : Finset W) : a.image f ⊆ U := Finset.image_mono f (Finset.subset_univ a)
    simpa only [Finset.coe_image] using
      (AffineIndependent.convexHull_inter (s := U) ha (sub s) (sub t)).symm
