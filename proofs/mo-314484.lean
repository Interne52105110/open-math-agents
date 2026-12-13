import OMAStatements.S_mo_314484
import Mathlib

/-!
Evaluation is bounded by the product of the input norms. Commute this linear map with integration and apply dominated differentiation.
-/

open OMA.S_mo_314484 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_314484.main := by
  intro E _ μ n k ω ω' bound c x₀ s hs hm hi hm' hb hbi hd
  constructor
  · intro v
    let L : ContinuousAlternatingMap ℝ (Fin n → ℝ) ℝ (Fin k) →ₗ[ℝ] ℝ :=
      { toFun := fun a => a v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let T := L.mkContinuous (∏ i, ‖v i‖) fun a => by
      rw [mul_comm]
      exact a.le_opNorm v
    exact congrArg (fun r : ℝ => c * r) (T.integral_comp_comm hi).symm
  · exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x t => ω t x) (F' := fun x t => ω' t x)
      hs hm hi hm' hb hbi hd).const_smul c
