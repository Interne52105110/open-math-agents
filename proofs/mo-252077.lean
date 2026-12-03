import OMAStatements.S_mo_252077
import Mathlib

/-!
Take φ z = z ^ 2 • e 0 and ψ z = z • e 0 (both polynomial, hence analytic). At z ≠ 0 the
multiplier 1 / z works and at z = 0 both vanish. A continuous multiplier a would satisfy
a z * z = 1 for all z ≠ 0, so the continuous function z ↦ a z * z would tend both to 1 and to
its value 0 at 0 along the punctured neighbourhoods of 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_252077.main := by
  intro H _ _ _ e
  have hsm : ∀ (c : ℝ) (i : ℕ), e.repr (c • e 0) i = c * e.repr (e 0) i := by
    intro c i
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hr : e.repr (e 0) 0 = 1 := by
    rw [HilbertBasis.repr_self, lp.single_apply_self]
  refine ⟨fun z => z ^ 2 • e 0, fun z => z • e 0, (contDiff_id.pow 2).smul contDiff_const,
    contDiff_id.smul contDiff_const, ?_, ?_⟩
  · intro z
    by_cases hz : z = 0
    · refine ⟨0, fun i => ?_⟩
      simp [hz]
    · refine ⟨z⁻¹, fun i => ?_⟩
      simp only [hsm]
      rw [← mul_assoc, pow_two, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  · rintro ⟨a, ha, h⟩
    have hone : ∀ z : ℝ, z ≠ 0 → a z * z = 1 := by
      intro z hz
      have h0 := h z 0
      simp only [hsm] at h0
      rw [hr] at h0
      have h3 : z * (a z * z - 1) = 0 := by linear_combination h0
      linarith [(mul_eq_zero.1 h3).resolve_left hz]
    have hc : Continuous (fun z => a z * z) := ha.mul continuous_id
    have h1 : Filter.Tendsto (fun z => a z * z) (nhdsWithin 0 {0}ᶜ) (nhds (a 0 * 0)) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h1
    have h2 : Filter.Tendsto (fun z => a z * z) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hone z hz).symm
    exact one_ne_zero (tendsto_nhds_unique h2 h1)
