import OMAStatements.S_mo_229329
import Mathlib

/-!
Telescope the increments before applying the linear map. The derivatives
follow from linearity and composition. Use zero diffusion and the path
of constant velocity one for the final example.
-/

open OMA.S_mo_229329 in
open scoped unitInterval ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_229329.main := by
  constructor
  · intro m d D x W t
    refine ⟨?_, ?_, hasFDerivAt_id x, ?_, ?_⟩
    · intro n q h0 hn
      rw [← map_sum, Finset.sum_range_sub (fun i => W (q i)), hn, h0]
      rfl
    · apply hasFDerivAt_const
    · exact (hasFDerivAt_const_add_iff x).mpr
        (((D x).comp (increment t)).hasFDerivAt)
    · intro D' hD
      exact (hasFDerivAt_id x).add
        (((ContinuousLinearMap.apply ℝ (Vec d) (increment t W)).hasFDerivAt).comp x hD)
  · let H : Path 0 := ⟨fun s => (s : ℝ) • (1 : Vec 0), by fun_prop⟩
    refine ⟨fun _ => 0, H, contDiff_const, ⟨0, le_rfl, by simp⟩, ?_, ?_⟩
    · intro s
      rw [intervalIntegral.integral_const, sub_zero]
      rfl
    · intro x W
      have e : picardOne (fun _ => (0 : Diffusion 0 0)) 1 x = fun _ => x := by
        funext V
        simp [picardOne]
      rw [e]
      simp [H]
