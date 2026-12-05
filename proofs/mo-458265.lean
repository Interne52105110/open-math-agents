import OMAStatements.S_mo_458265
import Mathlib

/-!
Let f : ℤ → G send n to g ^ n and s be its extension to the profinite completion
(universal property). Then s maps the generator to g, and s ≫ q agrees with the
identity on the dense image of ℤ (both send the generator 1 to the generator,
since q g = generator), so s ≫ q = 𝟙 by uniqueness in the universal property.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_458265.main := by
  intro G q g hq
  obtain ⟨f, hf⟩ : ∃ f : OMA.S_mo_458265.InfiniteCyclic ⟶ GrpCat.of G,
      ∀ n : Multiplicative ℤ, f n = g ^ n.toAdd :=
    ⟨GrpCat.ofHom (zpowersHom G g), fun _ => rfl⟩
  have h1 : f (Multiplicative.ofAdd (1 : ℤ)) = g := (hf _).trans (zpow_one g)
  have hs : (ProfiniteGrp.ProfiniteCompletion.lift f) OMA.S_mo_458265.generator = g := by
    have h := ConcreteCategory.congr_hom (ProfiniteGrp.ProfiniteCompletion.lift_eta f)
      (Multiplicative.ofAdd (1 : ℤ))
    exact h.trans h1
  refine ⟨ProfiniteGrp.ProfiniteCompletion.lift f, ?_, hs⟩
  apply ProfiniteGrp.ProfiniteCompletion.lift_unique
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
    ProfiniteGrp.ProfiniteCompletion.lift_eta, CategoryTheory.Functor.map_id]
  refine GrpCat.hom_ext (MonoidHom.ext_mint ?_)
  exact (congrArg (fun y => q y) h1).trans hq
