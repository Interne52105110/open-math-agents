import OMAStatements.S_mo_157536
import Mathlib

/-!
Each W i is a submodule, so it contains x + t • v. The derivative of s ↦ x + s • v is
(1 : ℝ) • v = v, from the derivative of the identity scaled by v, shifted by x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_157536.main := by
  intro E I _ _ W x v hx hv
  refine ⟨fun t i => add_mem (hx i) (Submodule.smul_mem _ t (hv i)), fun t => ?_⟩
  have h := ((hasDerivAt_id t).smul_const v).const_add x
  rw [one_smul] at h
  exact h
