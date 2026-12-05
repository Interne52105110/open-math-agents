import OMAStatements.S_mo_283673
import Mathlib

/-!
Forward: taking x = y shows that every ball centred in the support has positive finite mass and
that ε < 1; fix a point x₀ of the support (if any) and take V r := Λ (ball x₀ r), K := ε⁻¹.
Backward: take ε := K⁻¹ * K⁻¹ * 2⁻¹; then ε * Λ (ball y r) ≤ K⁻¹ * (V r / 2) < K⁻¹ * V r ≤ Λ (ball x r).
-/

theorem OMA.solution : type_of% @OMA.S_mo_283673.main := by
  intro X _ _ Λ
  constructor
  · rintro ⟨ε, hε, h⟩
    have key : ∀ r : ℝ, 0 < r → ∀ x ∈ Λ.support,
        Λ (Metric.ball x r) ≠ 0 ∧ Λ (Metric.ball x r) ≠ ⊤ ∧ ε < 1 := by
      intro r hr x hx
      have hxx := h r hr x hx x hx
      refine ⟨fun h0 => ?_, fun ht => ?_, ?_⟩
      · rw [h0, mul_zero] at hxx
        exact lt_irrefl _ hxx
      · rw [ht, ENNReal.mul_top hε.ne'] at hxx
        exact lt_irrefl _ hxx
      · by_contra h1
        rw [not_lt] at h1
        exact absurd (le_mul_of_one_le_left' h1) (not_le.mpr hxx)
    rcases (Λ.support).eq_empty_or_nonempty with hS | ⟨x₀, hx₀⟩
    · refine ⟨fun _ => 1, monotone_const, fun _ => ⟨one_pos, ENNReal.one_lt_top⟩, 1, le_rfl,
        ENNReal.one_lt_top, ?_⟩
      intro r x hx
      rw [hS] at hx
      exact absurd hx (Set.notMem_empty x)
    · have hε1 : ε < 1 := (key 1 one_pos x₀ hx₀).2.2
      have hεt : ε ≠ ⊤ := ne_top_of_lt hε1
      refine ⟨fun r => Λ (Metric.ball x₀ r), ?_, ?_, ε⁻¹, ENNReal.one_le_inv.mpr hε1.le,
        ENNReal.inv_lt_top.mpr hε, ?_⟩
      · intro r s hrs
        exact MeasureTheory.measure_mono (Metric.ball_subset_ball hrs)
      · intro r
        obtain ⟨h1, h2, -⟩ := key r r.2 x₀ hx₀
        exact ⟨pos_iff_ne_zero.mpr h1, lt_top_iff_ne_top.mpr h2⟩
      · intro r x hx
        refine ⟨?_, ?_⟩
        · rw [inv_inv]
          exact (h r r.2 x hx x₀ hx₀).le
        · have h2 : ε * Λ (Metric.ball x r) ≤ Λ (Metric.ball x₀ r) := (h r r.2 x₀ hx₀ x hx).le
          calc Λ (Metric.ball x r) = ε⁻¹ * (ε * Λ (Metric.ball x r)) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hε.ne' hεt, one_mul]
            _ ≤ ε⁻¹ * Λ (Metric.ball x₀ r) := by gcongr
  · rintro ⟨V, -, hV, K, hK1, hKt, hb⟩
    have hK0 : K ≠ 0 := (lt_of_lt_of_le one_pos hK1).ne'
    have hKt' : K ≠ ⊤ := hKt.ne
    refine ⟨K⁻¹ * K⁻¹ * 2⁻¹, ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hKt')
      (ENNReal.inv_ne_zero.mpr hKt')).ne' (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top), ?_⟩
    intro r hr x hx y hy
    obtain ⟨hv0, hvt⟩ := hV ⟨r, hr⟩
    have hy' : Λ (Metric.ball y r) ≤ K * V ⟨r, hr⟩ := (hb ⟨r, hr⟩ y hy).2
    have hx' : K⁻¹ * V ⟨r, hr⟩ ≤ Λ (Metric.ball x r) := (hb ⟨r, hr⟩ x hx).1
    have e : K⁻¹ * K⁻¹ * 2⁻¹ * (K * V ⟨r, hr⟩) = V ⟨r, hr⟩ / 2 * K⁻¹ := by
      rw [div_eq_mul_inv]
      calc K⁻¹ * K⁻¹ * 2⁻¹ * (K * V ⟨r, hr⟩) = (K⁻¹ * K) * (V ⟨r, hr⟩ * 2⁻¹ * K⁻¹) := by ac_rfl
        _ = V ⟨r, hr⟩ * 2⁻¹ * K⁻¹ := by rw [ENNReal.inv_mul_cancel hK0 hKt', one_mul]
    calc K⁻¹ * K⁻¹ * 2⁻¹ * Λ (Metric.ball y r) ≤ K⁻¹ * K⁻¹ * 2⁻¹ * (K * V ⟨r, hr⟩) := by gcongr
      _ = V ⟨r, hr⟩ / 2 * K⁻¹ := e
      _ < V ⟨r, hr⟩ * K⁻¹ := ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr hKt')
          (ENNReal.inv_ne_top.mpr hK0) (ENNReal.half_lt_self hv0.ne' hvt.ne)
      _ = K⁻¹ * V ⟨r, hr⟩ := mul_comm _ _
      _ ≤ Λ (Metric.ball x r) := hx'
