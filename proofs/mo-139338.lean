import OMAStatements.S_mo_139338
import Mathlib

/-!
Project onto the first summand. Conversely the range and kernel of an idempotent split the module.
-/

theorem OMA.solution : type_of% @OMA.S_mo_139338.main := by
  intro R M _ _ _
  constructor
  · rintro ⟨U, W, hu, hw, h⟩
    refine ⟨U.projection W h, Submodule.isIdempotentElem_projection h, ?_, ?_⟩
    · intro e
      apply hu
      rw [← Submodule.range_projection h, e, LinearMap.range_zero]
    · intro e
      apply hw
      rw [← Submodule.ker_projection h, e]
      exact LinearMap.ker_id
  · rintro ⟨e, he, h0, h1⟩
    have hp : IsIdempotentElem e := he
    refine ⟨LinearMap.range e, LinearMap.ker e, mt LinearMap.range_eq_bot.mp h0, ?_,
      LinearMap.IsIdempotentElem.isCompl hp⟩
    rw [LinearMap.IsIdempotentElem.ker_eq_range_one_sub hp]
    intro h
    exact h1 (sub_eq_zero.mp (LinearMap.range_eq_bot.mp h)).symm
