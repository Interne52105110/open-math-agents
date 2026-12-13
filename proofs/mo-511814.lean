import OMAStatements.S_mo_511814
import Mathlib

/-!
The sup norm bounds every value along the map.
Identity and composition hold by evaluation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_511814.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M N _ _ f g
    apply (BoundedContinuousFunction.norm_le (norm_nonneg g)).2
    intro x
    exact g.norm_coe_le_norm (f x)
  · intro M _
    rfl
  · intro L M N _ _ _ f g
    rfl
