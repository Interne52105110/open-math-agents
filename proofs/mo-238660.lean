import OMAStatements.S_mo_238660
import Mathlib

/-!
Part 1: in the monoid `WithOne A` the value of a bracketing is the product of its leaves.
Parts 2 and 3: Mathlib's coherence theorem. The free monoidal category is thin, and the normal
form of an object is the left fold of its word, so objects with the same word have equal normal
forms and are isomorphic through them.
-/

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_238660.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ s t h
    have hv : ∀ s : OMA.S_mo_238660.Bracketing A, ((OMA.S_mo_238660.value s : A) : WithOne A) =
        ((OMA.S_mo_238660.leaves s).map (fun a => (a : WithOne A))).prod := by
      intro s
      induction s with
      | leaf a => simp [OMA.S_mo_238660.value, OMA.S_mo_238660.leaves]
      | node s t ih1 ih2 => simp [OMA.S_mo_238660.value, OMA.S_mo_238660.leaves, ih1, ih2]
    apply WithOne.coe_injective
    rw [hv, hv, h]
  · intro A s t h
    have hn : ∀ (X : FreeMonoidalCategory A) (n : FreeMonoidalCategory.NormalMonoidalObject A),
        FreeMonoidalCategory.normalizeObj X n = (OMA.S_mo_238660.word X).foldl
          (fun m a => FreeMonoidalCategory.NormalMonoidalObject.tensor m a) n := by
      intro X
      induction X with
      | of a => intro n; rfl
      | unit => intro n; rfl
      | tensor X Y ih1 ih2 =>
        intro n
        show FreeMonoidalCategory.normalizeObj Y (FreeMonoidalCategory.normalizeObj X n) =
          (OMA.S_mo_238660.word X ++ OMA.S_mo_238660.word Y).foldl
            (fun m a => FreeMonoidalCategory.NormalMonoidalObject.tensor m a) n
        rw [List.foldl_append, ih2, ih1]
    have hobj : (FreeMonoidalCategory.fullNormalize A ⋙ FreeMonoidalCategory.inclusion).obj s =
        (FreeMonoidalCategory.fullNormalize A ⋙ FreeMonoidalCategory.inclusion).obj t := by
      show FreeMonoidalCategory.inclusionObj
          (FreeMonoidalCategory.normalizeObj s FreeMonoidalCategory.NormalMonoidalObject.unit) =
        FreeMonoidalCategory.inclusionObj
          (FreeMonoidalCategory.normalizeObj t FreeMonoidalCategory.NormalMonoidalObject.unit)
      rw [hn s, hn t, h]
    let i : s ≅ t := (FreeMonoidalCategory.fullNormalizeIso A).app s ≪≫ eqToIso hobj ≪≫
      ((FreeMonoidalCategory.fullNormalizeIso A).app t).symm
    exact ⟨i, fun f => Subsingleton.elim _ _⟩
  · intro A C _ _ F s t f g
    exact congrArg _ (Subsingleton.elim f g)
