import OMAStatements.S_mo_455658
import Mathlib

/-!
Equality after applying the map implies equality of the corresponding
pure tensors. Localization clears a nonzero denominator, which cancels.
-/

theorem OMA.solution : type_of% @OMA.S_mo_455658.main := by
  intro R K M N _ _ _ _ _ _ _ _ _ _ f hf
  have inj : Function.Injective f := by
    intro x y he
    have e : TensorProduct.mk R K M 1 x = TensorProduct.mk R K M 1 y := by
      apply hf
      simp only [TensorProduct.mk_apply, LinearMap.baseChange_tmul, he]
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors R)
      (f := TensorProduct.mk R K M 1) e
    exact smul_right_injective M (nonZeroDivisors.ne_zero s.property) hs
  exact ⟨inj, LinearMap.ker_eq_bot.mpr inj⟩
