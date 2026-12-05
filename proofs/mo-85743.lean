import OMAStatements.S_mo_85743
import Mathlib

/-!
The statement is false. Take the trivial representation `π t = id`, `f = 1`, `v = (0, 1)` and the
seminorm `p (z₁, z₂) = ‖z₁‖`, which is continuous and nonzero. Then `p (f t • π t v) = 0` is
integrable, while `t ↦ (0, 1)` is a nonzero constant on `ℝ`, which has infinite measure.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85743.main) := by
  intro h
  let p : Seminorm ℂ (ℂ × ℂ) := (normSeminorm ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ)
  have hp : ∀ z : ℂ × ℂ, p z = ‖z.1‖ := fun _ => rfl
  have hp0 : p ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 ((1 : ℂ), (0 : ℂ))
    rw [hp, zero_apply] at h1
    norm_num at h1
  have hpc : Continuous p := by
    have e : (p : ℂ × ℂ → ℝ) = fun z => ‖z.1‖ := funext hp
    rw [e]
    exact continuous_fst.norm
  have hint : MeasureTheory.Integrable
      (fun _ : ℝ => p ((1 : ℂ) • ContinuousLinearMap.id ℂ (ℂ × ℂ) ((0 : ℂ), (1 : ℂ))))
      MeasureTheory.volume := by
    have e : (fun _ : ℝ => p ((1 : ℂ) • ContinuousLinearMap.id ℂ (ℂ × ℂ) ((0 : ℂ), (1 : ℂ))))
        = fun _ => 0 := by
      funext t
      rw [hp]
      simp
    rw [e]
    exact MeasureTheory.integrable_zero _ _ _
  have h3 := h (fun _ => ContinuousLinearMap.id ℂ (ℂ × ℂ)) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => contDiff_const) (fun _ => (1 : ℂ)) contDiff_const ((0 : ℂ), (1 : ℂ)) p hp0 hpc hint
  have h2 : MeasureTheory.Integrable (fun _ : ℝ => ((0 : ℂ), (1 : ℂ))) MeasureTheory.volume := by
    simpa using h3
  rcases MeasureTheory.integrable_const_iff.1 h2 with h0 | hfin
  · simp at h0
  · have h4 := hfin.measure_univ_lt_top
    rw [Real.volume_univ] at h4
    exact lt_irrefl _ h4
