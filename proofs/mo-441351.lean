import OMAStatements.S_mo_441351
import Mathlib

/-!
Take γ u = -u and θ = 0: the observation map is then identically 0, so its pushforward of Lebesgue
measure is ⊤ • dirac 0. For the set B = [0,1], the right-hand side equals ⊤ * K 0 B, which is 0 or ⊤,
while the volume of B is 1.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_441351.main := by
  refine ⟨fun u => -u, 0, measurable_neg, ?_⟩
  rintro ⟨K, hK⟩
  have hobs : OMA.S_mo_441351.observation (fun u => -u) 0 = fun _ => (0 : ℝ) := by
    funext g
    show -(-(-g + 0)) + g = 0
    ring
  obtain ⟨_, h⟩ := hK (Icc 0 1) measurableSet_Icc
  rw [hobs, Measure.map_const, lintegral_smul_measure, lintegral_dirac, Real.volume_univ,
    Real.volume_Icc, smul_eq_mul] at h
  by_cases hc : K 0 (Icc 0 1) = 0
  · rw [hc, mul_zero] at h
    norm_num at h
  · rw [ENNReal.top_mul hc] at h
    exact ENNReal.ofReal_ne_top h
