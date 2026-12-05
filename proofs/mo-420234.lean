import OMAStatements.S_mo_420234
import Mathlib

/-!
(1) Take L = μ ∘ A; continuity of μ transports the generator limit.
(2) Integration against a Dirac mass is evaluation, and evaluation at 0 is continuous.
(3) The functions sin (ω x) have generator ω cos (ω x) (uniform Taylor bounds), so g 0 = ω,
while the right-hand side is bounded by the total masses; take ω larger than them.
-/

open Filter MeasureTheory Topology in
theorem OMA.solution : type_of% @OMA.S_mo_420234.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ P D A hP μ
    refine ⟨(μ : E →ₗ[ℝ] ℝ) ∘ₗ A, fun _ => rfl, fun f => ?_, fun f => ?_⟩
    · have h : Tendsto (fun t : ℝ => t⁻¹ • (P t f - f)) (𝓝[>] 0) (𝓝 (A f)) := hP f
      refine ((μ.continuous.tendsto _).comp h).congr fun t => ?_
      show μ (t⁻¹ • (P t f - f)) = _
      rw [map_smul, map_sub, smul_eq_mul, div_eq_inv_mul]
    · show ‖μ (A f)‖ ≤ _
      exact (μ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))
  · intro f g h
    have h' : Tendsto (fun t : ℝ => t⁻¹ • (OMA.S_mo_420234.translation t f - f)) (𝓝[>] 0)
        (𝓝 g) := h
    have hev := ((continuous_eval_const (0 : ℝ)).tendsto g).comp h'
    refine hev.congr fun t => ?_
    show (t⁻¹ • (OMA.S_mo_420234.translation t f - f)) 0 = _
    rw [integral_dirac, integral_dirac,
      show (t⁻¹ • (OMA.S_mo_420234.translation t f - f)) 0 = t⁻¹ * (f (0 + t) - f 0) from rfl,
      zero_add, div_eq_inv_mul]
  · rintro ⟨νp, νm, _, _, hν⟩
    have hC : 0 ≤ νp.real Set.univ + νm.real Set.univ :=
      add_nonneg measureReal_nonneg measureReal_nonneg
    have hω : 0 < νp.real Set.univ + νm.real Set.univ + 1 := by linarith
    obtain ⟨F, hF⟩ : ∃ F : OMA.S_mo_420234.Tests, ∀ x,
        F x = Real.sin ((νp.real Set.univ + νm.real Set.univ + 1) * x) :=
      ⟨BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => Real.sin ((νp.real Set.univ + νm.real Set.univ + 1) * x)) (by fun_prop) 1
        (fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _), fun _ => rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : OMA.S_mo_420234.Tests, ∀ x,
        G x = (νp.real Set.univ + νm.real Set.univ + 1) *
          Real.cos ((νp.real Set.univ + νm.real Set.univ + 1) * x) :=
      ⟨BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => (νp.real Set.univ + νm.real Set.univ + 1) *
          Real.cos ((νp.real Set.univ + νm.real Set.univ + 1) * x)) (by fun_prop)
        |νp.real Set.univ + νm.real Set.univ + 1|
        (fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)), fun _ => rfl⟩
    generalize hωd : νp.real Set.univ + νm.real Set.univ + 1 = ω at hω hF hG
    have hgen : OMA.S_mo_420234.IsGeneratorValue OMA.S_mo_420234.translation F G := by
      unfold OMA.S_mo_420234.IsGeneratorValue
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hup : Tendsto (fun t : ℝ => ω ^ 2 * t / 2 + ω ^ 3 * t ^ 2 / 6) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ => ω ^ 2 * t / 2 + ω ^ 3 * t ^ 2 / 6) := by fun_prop
        exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hup
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 < t := ht
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
      rw [show (t⁻¹ • (OMA.S_mo_420234.translation t F - F) - G) x =
        t⁻¹ * (F (x + t) - F x) - G x from rfl, hF, hF, hG, Real.norm_eq_abs, mul_add,
        Real.sin_add]
      have hh : 0 < ω * t := mul_pos hω ht
      have hc1 := Real.one_sub_sq_div_two_le_cos (x := ω * t)
      have hc2 := Real.cos_le_one (ω * t)
      have hs1 := Real.sin_gt_sub_cube hh
      have hs2 := Real.sin_lt hh
      have key : t⁻¹ * (Real.sin (ω * x) * Real.cos (ω * t) + Real.cos (ω * x) * Real.sin (ω * t)
          - Real.sin (ω * x)) - ω * Real.cos (ω * x) =
          t⁻¹ * (Real.sin (ω * x) * (Real.cos (ω * t) - 1) +
            Real.cos (ω * x) * (Real.sin (ω * t) - ω * t)) := by
        linear_combination (ω * Real.cos (ω * x)) * inv_mul_cancel₀ ht.ne'
      have e1 : |Real.sin (ω * x) * (Real.cos (ω * t) - 1)| ≤ (ω * t) ^ 2 / 2 := by
        rw [abs_mul]
        calc |Real.sin (ω * x)| * |Real.cos (ω * t) - 1| ≤ 1 * |Real.cos (ω * t) - 1| :=
              mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
          _ ≤ (ω * t) ^ 2 / 2 := by
              rw [one_mul, abs_le]
              constructor <;> linarith
      have e2 : |Real.cos (ω * x) * (Real.sin (ω * t) - ω * t)| ≤ (ω * t) ^ 3 / 6 := by
        rw [abs_mul]
        calc |Real.cos (ω * x)| * |Real.sin (ω * t) - ω * t| ≤
              1 * |Real.sin (ω * t) - ω * t| :=
              mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
          _ ≤ (ω * t) ^ 3 / 6 := by
              rw [one_mul, abs_le]
              constructor <;> linarith
      rw [key, abs_mul, abs_of_pos (inv_pos.mpr ht)]
      calc t⁻¹ * |Real.sin (ω * x) * (Real.cos (ω * t) - 1) +
            Real.cos (ω * x) * (Real.sin (ω * t) - ω * t)| ≤
            t⁻¹ * ((ω * t) ^ 2 / 2 + (ω * t) ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add e1 e2))
              (inv_pos.mpr ht).le
        _ = ω ^ 2 * t / 2 + ω ^ 3 * t ^ 2 / 6 := by
            linear_combination (ω ^ 2 * t / 2 + ω ^ 3 * t ^ 2 / 6) * inv_mul_cancel₀ ht.ne'
    have hval := hν F G hgen
    rw [hG, mul_zero, Real.cos_zero, mul_one] at hval
    have hFb : ∀ x, ‖F x‖ ≤ 1 := fun x => by
      rw [hF, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    have i1 := norm_integral_le_of_norm_le_const (μ := νp) (Eventually.of_forall hFb)
    have i2 := norm_integral_le_of_norm_le_const (μ := νm) (Eventually.of_forall hFb)
    rw [Real.norm_eq_abs, one_mul] at i1 i2
    have j1 := (abs_le.mp i1).2
    have j2 := (abs_le.mp i2).1
    linarith
