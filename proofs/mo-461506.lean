import OMAStatements.S_mo_461506
import Mathlib

/-!
Apply the complementary projection identities and reverse the equality in the unique decomposition.
-/

theorem OMA.solution : type_of% @OMA.S_mo_461506.main := by
  intro R M _ _ _ e he
  have hp : IsIdempotentElem e := he
  refine ⟨(LinearMap.IsIdempotentElem.isCompl hp), hp.one_sub, (LinearMap.IsIdempotentElem.ker_eq_range_one_sub hp).symm,
    (LinearMap.IsIdempotentElem.range_eq_ker_one_sub hp).symm, ?_⟩
  intro x
  obtain ⟨p, h, hu⟩ := Submodule.existsUnique_add_of_isCompl_prod (LinearMap.IsIdempotentElem.isCompl hp) x
  exact ⟨p, h.symm, fun q hq => hu q hq.symm⟩
