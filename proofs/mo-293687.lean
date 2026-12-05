import OMAStatements.S_mo_293687
import Mathlib

/-!
The extension operator is the pointwise application of `A`. Membership in `L^s`, the weak
derivative identities (since `A` commutes with Bochner integrals) and the pointwise bound
`‖A x‖ ≤ ‖A‖ ‖x‖` give everything, with the constant `‖A‖₊ + 1`.
-/

open MeasureTheory Set in
open scoped ENNReal NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_293687.main := by
  intro X Y _ _ _ _ _ _ R A hRA
  refine ⟨‖A‖₊ + 1, add_pos_of_nonneg_of_pos (zero_le) one_pos, fun T r s _ _ _ => ?_⟩
  let E : (Fin (r + 1) → ℝ → X) →ₗ[ℝ] (Fin (r + 1) → ℝ → Y) :=
    { toFun := fun u j t => A (u j t)
      map_add' := fun u v => by
        funext j t
        simp
      map_smul' := fun c u => by
        funext j t
        simp }
  refine ⟨E, fun u j t => rfl, fun u hu => ?_⟩
  obtain ⟨hmem, hweak⟩ := hu
  refine ⟨⟨fun j => A.comp_memLp' (hmem j), fun j φ hφ hc hsupp => ?_⟩,
    Filter.Eventually.of_forall fun t j => hRA (u j t), ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hweak j φ hφ hc hsupp
    have e1 : (fun t => deriv φ t • E u j.castSucc t) =
        fun t => A (deriv φ t • u j.castSucc t) := by
      funext t
      exact (map_smul A _ _).symm
    have e2 : (fun t => φ t • E u j.succ t) = fun t => A (φ t • u j.succ t) := by
      funext t
      exact (map_smul A _ _).symm
    rw [e1, e2]
    exact ⟨A.integrable_comp h1, A.integrable_comp h2,
      by rw [A.integral_comp_comm h1, A.integral_comp_comm h2, h3, map_neg]⟩
  · have hj : ∀ j, eLpNorm (E u j) (s : ℝ≥0∞) (volume.restrict (Ioo 0 T)) ≤
        ((‖A‖₊ + 1 : ℝ≥0) : ℝ≥0∞) * eLpNorm (u j) (s : ℝ≥0∞) (volume.restrict (Ioo 0 T)) := by
      intro j
      have hb : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖E u j t‖₊ ≤ (‖A‖₊ + 1) * ‖u j t‖₊ :=
        Filter.Eventually.of_forall fun t =>
          (A.le_opNNNorm (u j t)).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le))
      exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hb _
    calc (∑ j, eLpNorm (E u j) (s : ℝ≥0∞) (volume.restrict (Ioo 0 T)))
        ≤ ∑ j, ((‖A‖₊ + 1 : ℝ≥0) : ℝ≥0∞) * eLpNorm (u j) (s : ℝ≥0∞) (volume.restrict (Ioo 0 T)) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = _ := (Finset.mul_sum _ _ _).symm
