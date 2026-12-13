import OMAStatements.S_mse_5113277
import Mathlib

/-!
Take a spatially uniform flow accelerating along the first axis.
A linear pressure supplies its acceleration, but at time one the
energy density is one throughout a space of infinite volume.
-/

open OMA.S_mse_5113277 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_5113277.main) := by
  intro h
  let u : ℝ → Space → Space := fun t _ i => if i = 0 then t else 0
  let p : ℝ → Space → ℝ := fun _ x => -x 0
  have hs : SmoothUnforced 1 u p := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = 0
      · simp only [u, if_pos hi]
        exact contDiff_fst.contDiffOn
      · simp only [u, if_neg hi]
        exact contDiff_const.contDiffOn
    · unfold p
      fun_prop
    · intro x
      funext i
      simp [u]
    · intro t _ x
      simp [spatialDeriv, u]
    · intro t _ x i
      by_cases hi : i = 0
      · subst i
        simp [spatialDeriv, u, p, show deriv (fun y : ℝ => -y) (x 0) = -1 from (hasDerivAt_id' (x 0)).neg.deriv]
      · simp [spatialDeriv, u, p, hi, Function.update_of_ne (Ne.symm hi)]
  obtain ⟨C,hC⟩ := h 1 one_pos u p hs
  have hv : volume (Set.univ : Set Space) = ⊤ := by
    rw [show (volume : Measure Space) =
      Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) from rfl, Measure.pi_univ]
    simp
  have he : energy u 1 = ⊤ := by
    simp [energy, u, lintegral_const, hv]
  have hc := hC 1 zero_le_one
  rw [he] at hc
  exact (not_lt_of_ge le_top) hc
