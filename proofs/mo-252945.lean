import OMAStatements.S_mo_252945
import Mathlib

/-!
Expand squared distance and integrate the linear term against the mean.
The remaining square is nonnegative, vanishing exactly at the mean.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_252945.main := by
  intro H _ _ _ _ P _ h
  let m := ∫ x, x ∂P
  have hi : Integrable (fun x : H => x) P := h.integrable (by norm_num)
  have hs : Integrable (fun x : H => ‖x‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have formula (p : H) : ∫ x, ‖p - x‖ ^ 2 ∂P =
      ‖p‖ ^ 2 - 2 * @inner ℝ H _ p m + ∫ x, ‖x‖ ^ 2 ∂P := by
    have hu : Integrable (fun x : H => 2 * @inner ℝ H _ p x) P :=
      (hi.const_inner p).const_mul 2
    simp_rw [norm_sub_sq_real]
    have hd : Integrable (fun x : H => ‖p‖ ^ 2 - 2 * @inner ℝ H _ p x) P :=
      (integrable_const _).sub hu
    rw [integral_add hd hs,
      integral_sub (integrable_const (‖p‖ ^ 2)) hu, integral_const_mul, integral_inner hi]
    simp [m]
  have hv (p : H) : ∫ x, ‖p - x‖ ^ 2 ∂P =
      (∫ x, ‖x - m‖ ^ 2 ∂P) + ‖p - m‖ ^ 2 := by
    rw [show (∫ x, ‖x - m‖ ^ 2 ∂P) = ∫ x, ‖m - x‖ ^ 2 ∂P by
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg (· ^ 2) (norm_sub_rev x m))]
    rw [formula, formula, norm_sub_sq_real, real_inner_self_eq_norm_sq]
    ring
  refine ⟨hv, fun p => ⟨?_, ?_⟩⟩
  · intro hp
    have he := hp m
    rw [hv, hv, sub_self, norm_zero] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖p - m‖] : ‖p - m‖ = 0))
  · intro hp q
    change p = m at hp
    rw [hp, hv, hv q, sub_self, norm_zero]
    nlinarith [sq_nonneg ‖q - m‖]
