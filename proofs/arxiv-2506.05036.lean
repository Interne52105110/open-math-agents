import OMAStatements.S_arxiv_2506_05036
import Mathlib

/-!
With T = tan (Θ / 2) > 0 the function is arctan (T / cosh t): it is smooth as a composition, strictly
decreasing for t > 0 because cosh is strictly increasing there, tends to arctan T = Θ / 2 at 0 by
continuity, and tends to arctan 0 = 0 at infinity because cosh t ≥ exp t / 2 tends to infinity.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_05036.main := by
  intro Θ h0 hpi
  have hf : OMA.S_arxiv_2506_05036.equalRadiusAngle Θ =
      fun t => Real.arctan (Real.tan (Θ / 2) / Real.cosh t) := rfl
  rw [hf]
  have hT : 0 < Real.tan (Θ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hcd : ContDiff ℝ 1 (fun t => Real.arctan (Real.tan (Θ / 2) / Real.cosh t)) :=
    Real.contDiff_arctan.comp
      (contDiff_const.div Real.contDiff_cosh (fun t => (Real.cosh_pos t).ne'))
  have hcont := hcd.continuous
  refine ⟨hcd.contDiffOn, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    have hs' : (0 : ℝ) < s := hs
    have ht' : (0 : ℝ) < t := ht
    apply Real.arctan_strictMono
    apply div_lt_div_of_pos_left hT (Real.cosh_pos s)
    rw [Real.cosh_lt_cosh, abs_of_pos hs', abs_of_pos ht']
    exact hst
  · have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Real.cosh_zero, div_one, Real.arctan_tan (by linarith) (by linarith)] at h
    exact h
  · have hc : Filter.Tendsto Real.cosh Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun x => ?_)
        (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      rw [Real.cosh_eq]
      have := (Real.exp_pos (-x)).le
      linarith
    have h := (Real.continuous_arctan.tendsto 0).comp
      ((tendsto_const_nhds (x := Real.tan (Θ / 2))).div_atTop hc)
    rw [Real.arctan_zero] at h
    exact h
