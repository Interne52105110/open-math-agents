import OMAStatements.S_mo_337249
import Mathlib

/-!
This is the Lax-Milgram theorem. Mathlib gives, for a coercive bilinear form `B`, a continuous
linear equivalence `e` of `V` with `B v w` equal to the inner product of `e v` and `w`. By the
Riesz representation theorem the functional is the inner product with some vector `y`, and
the preimage of `y` under `e` is the solution.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337249.main := by
  intro V _ _ _ B hB l
  refine ⟨hB.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ V).symm l),
    fun v => ?_⟩
  rw [← hB.continuousLinearEquivOfBilin_apply _ v, ContinuousLinearEquiv.apply_symm_apply,
    InnerProductSpace.toDual_symm_apply]
