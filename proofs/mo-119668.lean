import OMAStatements.S_mo_119668
import Mathlib

/-!
Express the angular kernel as the norm of a projected linear map.
It is invariant under ray normalization and bounded by the integrable
ratio times the input norm. Integrate against the nonzero positive
difference of pushforwards, using injectivity on the tangent space.
-/

open OMA.S_mo_119668 MeasureTheory InnerProductGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_119668.main := by
  intro n μ ν _ _ hle hne hi _ x hx
  have xn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have nz (A : SPD n) (y : E n) (hy : y ≠ 0) : A.val y ≠ 0 := by
    intro h
    have hh := A.property.2 y hy
    rw [h, inner_zero_right] at hh
    exact lt_irrefl _ hh
  have np (A : SPD n) : 0 < ‖A.val x‖ := norm_pos_iff.mpr (nz A x xn)
  have op (A : SPD n) : 0 < ‖A.val‖ := by
    apply norm_pos_iff.mpr
    intro h
    exact nz A x xn (by rw [h]; rfl)
  let S (A : SPD n) : E n →L[ℝ] E n := ‖A.val x‖⁻¹ • A.val
  let Q (A : SPD n) (v : E n) := S A v - inner ℝ (S A x) (S A v) • S A x
  let K (v : E n) (A : SPD n) := ‖Q A v‖
  have sn (A : SPD n) (v : E n) : ‖S A v‖ = ‖A.val v‖ / ‖A.val x‖ := by
    change ‖‖A.val x‖⁻¹ • A.val v‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (np A)).le, div_eq_mul_inv, mul_comm]
  have sx (A : SPD n) : ‖S A x‖ = 1 := by rw [sn, div_self (np A).ne']
  have angleEq (u v : E n) (hu : ‖u‖ = 1) :
      ‖v - inner ℝ u v • u‖ = ‖v‖ * |Real.sin (angle u v)| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u v, norm_smul,
      Real.norm_eq_abs, hu, mul_one, sq_abs, mul_pow, sq_abs, ← cos_angle_mul_norm_mul_norm,
      hu, one_mul]
    linear_combination -‖v‖ ^ 2 * Real.sin_sq_add_cos_sq (angle u v)
  have ka (v : E n) (A : SPD n) : K v A = angularKernel A x v := by
    unfold K Q angularKernel
    rw [angleEq _ _ (sx A), sn]
    change _ * |Real.sin (angle (‖A.val x‖⁻¹ • A.val x) (‖A.val x‖⁻¹ • A.val v))| = _
    rw [angle_smul_smul (inv_ne_zero (np A).ne')]
  have kr (v : E n) (A : SPD n) : K v (rayRepresentative A) = K v A := by
    rw [ka, ka]
    let c := ‖A.val‖⁻¹
    have hc : 0 < c := inv_pos.mpr (op A)
    change ‖c • A.val v‖ / ‖c • A.val x‖ * |Real.sin (angle (c • A.val x) (c • A.val v))| = _
    rw [angle_smul_smul hc.ne', norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc.ne')]
    rfl
  have mr : Measurable (@rayRepresentative n) := by
    apply Measurable.subtype_mk
    change Measurable (fun A : SPD n => ‖A.val‖⁻¹ • A.val)
    fun_prop
  have mk (v : E n) : Measurable (K v) := by
    have ms (y : E n) : Measurable (fun A => S A y) := by
      change Measurable (fun A : SPD n => ‖A.val x‖⁻¹ • A.val y)
      fun_prop
    unfold K Q
    exact ((ms v).sub (((ms x).inner (𝕜 := ℝ) (ms v)).smul (ms x))).norm
  let M := μ.map rayRepresentative
  let N := ν.map rayRepresentative
  let δ := M - N
  have hd : δ + N = M := Measure.sub_add_cancel_of_le hle
  have dn : δ ≠ 0 := by
    intro h
    rw [h, zero_add] at hd
    exact hne hd
  have km (v : E n) : Integrable (K v) M := by
    apply (integrable_map_measure (mk v).aestronglyMeasurable mr.aemeasurable).mpr
    apply ((hi x hx).mul_const ‖v‖).mono ((mk v).comp mr).aestronglyMeasurable
    filter_upwards with A
    rw [Function.comp_apply, kr, Real.norm_of_nonneg (show 0 ≤ K v A from norm_nonneg _), ka]
    refine le_trans ?_ (le_abs_self _)
    unfold angularKernel ratio
    rw [div_mul_eq_mul_div ‖A.val‖]
    calc
      _ ≤ ‖A.val v‖ / ‖A.val x‖ := mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
      _ ≤ _ := div_le_div_of_nonneg_right (A.val.le_opNorm v) (norm_nonneg _)
  have kd (v : E n) : Integrable (K v) δ := by
    have h := km v
    rw [← hd] at h
    exact h.left_of_add_measure
  have trans (ρ : Measure (SPD n)) (v : E n) :
      (∫ A, angularKernel A x v ∂ρ) = ∫ A, K v A ∂ρ.map rayRepresentative := by
    rw [integral_map mr.aemeasurable (mk v).aestronglyMeasurable]
    simp only [kr, ka]
  have eq (v : E n) : lagrangian μ ν x v = ∫ A, K v A ∂δ := by
    unfold lagrangian
    rw [trans, trans]
    change (∫ A, K v A ∂M) - (∫ A, K v A ∂N) = _
    have h := km v
    rw [← hd] at h ⊢
    rw [integral_add_measure (kd v) h.right_of_add_measure, add_sub_cancel_right]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq]
    simp [K, Q]
  · intro v hv hn
    rw [eq, integral_pos_iff_support_of_nonneg (fun _ => norm_nonneg _) (kd v)]
    have hs : Function.support (K v) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro A
      change ‖Q A v‖ ≠ 0
      apply norm_ne_zero_iff.mpr
      intro h
      let c := inner ℝ (S A x) (S A v)
      have hz : S A (v - c • x) = 0 := by rw [map_sub, map_smul]; exact h
      have hvx : v - c • x = 0 := by
        by_contra hb
        exact smul_ne_zero (inv_ne_zero (np A).ne') (nz A _ hb) hz
      have hh := congrArg (fun y => inner ℝ x y) (sub_eq_zero.mp hvx)
      change inner ℝ x v = inner ℝ x (c • x) at hh
      rw [hv, real_inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow, mul_one] at hh
      rw [← hh, zero_smul, sub_zero] at hvx
      exact hn hvx
    rw [hs]
    exact Measure.measure_univ_pos.mpr dn
  · intro c v _
    rw [eq, eq, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with A
    unfold K Q
    rw [map_smul, real_inner_smul_right, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
  · intro u v _ _
    rw [eq, eq, eq, ← integral_add (kd u) (kd v)]
    apply integral_mono (kd _) ((kd u).add (kd v))
    intro A
    change ‖Q A (u + v)‖ ≤ ‖Q A u‖ + ‖Q A v‖
    have add : Q A (u + v) = Q A u + Q A v := by
      unfold Q
      rw [map_add, inner_add_right, add_smul]
      abel
    rw [add]
    exact norm_add_le _ _
