import OMAStatements.S_mo_279903
import Mathlib

/-!
Minimize the quadratic form on the compact unit sphere and rescale each nonzero vector.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279903.main := by
  intro E _ _ _ _ R hc hp
  have unit (v : E) (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨u, hu, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    ⟨_, unit x hx⟩ hc.continuousOn
  have h (v : E) : R u u * ‖v‖ ^ 2 ≤ R v v := by
    by_cases hv : v = 0
    · simp [hv]
    have hmin : R u u ≤ R (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hm (unit v hv)
    rw [map_smul, map_smul R, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hmin
    have hn := norm_pos_iff.mpr hv
    rw [← mul_assoc, ← sq, inv_pow, inv_mul_eq_div] at hmin
    exact (le_div_iff₀ (pow_pos hn 2)).mp hmin
  refine ⟨R u u, hp u ?_, h, ?_⟩
  · intro he
    simp [he] at hu
  · intro G T ht g v
    simpa only [ht] using h (T g v)
