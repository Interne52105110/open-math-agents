import OMAStatements.S_mo_335036
import Mathlib

/-!
The character equations cut out closed equalizers in the compact
Hausdorff product of circles. Intersect over all pairs.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335036.main := by
  intro G _
  have hc : IsClosed (OMA.S_mo_335036.charSet G) := by
    unfold OMA.S_mo_335036.charSet
    change IsClosed ({f : G → Circle | f 0 = 1} ∩
      {f : G → Circle | ∀ x y, f (x + y) = f x * f y})
    apply IsClosed.inter
    · exact isClosed_eq (continuous_apply 0) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).mul (continuous_apply y))
  exact ⟨hc, hc.isCompact, isCompact_iff_compactSpace.mp hc.isCompact, inferInstance⟩
