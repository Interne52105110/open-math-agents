import OMAStatements.S_mo_343408
import Mathlib

/-!
Cocone legs agree along every morphism, so they descend to connected components. For a connected category compare with the usual constant colimit.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_343408.main := by
  intro C D _ _ _ S
  let legs (s : Cocone ((Functor.const C).obj S)) : C ⥤ Discrete (S ⟶ s.pt) :=
    { obj := fun j => Discrete.mk (s.ι.app j)
      map := fun {i j} f => Discrete.eqToHom (by simpa using (s.w f).symm) }
  let d (s : Cocone ((Functor.const C).obj S)) :=
    ConnectedComponents.liftFunctor C (legs s)
  have hc : IsColimit (OMA.S_mo_343408.constCocone C S) := by
    refine { desc := fun s => Sigma.desc (d s)
             fac := ?_
             uniq := ?_ }
    · intro s j
      exact Sigma.ι_desc (d s) (CategoryTheory.ConnectedComponents.mk j)
    · intro s m hm
      apply Sigma.hom_ext
      intro i
      induction i using Quotient.inductionOn' with
      | _ j =>
        exact (hm j).trans (Sigma.ι_desc (d s) (CategoryTheory.ConnectedComponents.mk j)).symm
  exact ⟨⟨hc⟩, fun _ => ⟨hc.coconePointUniqueUpToIso (isColimitConstCocone C S)⟩⟩
