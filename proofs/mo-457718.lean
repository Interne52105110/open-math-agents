import OMAStatements.S_mo_457718
import Mathlib

/-!
Use the exponential at the left endpoint as a lower bound.
For oscillatory integrals each integration by parts contributes a frequency
factor in norm. Compare the resulting bound with the inverse-square series.
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_457718.main := by
  constructor
  · intro a b ha hab f cf hf hi
    have lower (r : ℝ) (_ : 0 ≤ r) :
        Real.exp (a * Real.sqrt r) * (∫ t in a..b, f t) ≤
        ∫ t in a..b, Real.exp (t * Real.sqrt r) * f t := by
      rw [← intervalIntegral.integral_const_mul]
      have ce : Continuous (fun t => Real.exp (t * Real.sqrt r)) := by fun_prop
      apply intervalIntegral.integral_mono_on hab.le
        ((continuousOn_const.mul cf).intervalIntegrable_of_Icc hab.le)
        ((ce.continuousOn.mul cf).intervalIntegrable_of_Icc hab.le)
      intro t ht
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right ht.1 (Real.sqrt_nonneg _))) (hf t ht)
    refine ⟨lower, ?_⟩
    intro M
    let y := M / (∫ t in a..b, f t)
    refine ⟨(|y|/a)^2, sq_nonneg _, lt_of_lt_of_le ?_ (lower _ (sq_nonneg _))⟩
    rw [← div_lt_iff₀ hi, Real.sqrt_sq (by positivity), mul_div_cancel₀ _ ha.ne']
    exact (le_abs_self y).trans_lt (by linarith [Real.add_one_le_exp |y|])
  intro a b hab m f df cf bd
  let F (r : ℕ) := deriv^[r] f
  let C := ∫ t in a..b, ‖F m t‖
  have bound (ω : ℝ) (hω : 0 < ω) :
      ‖∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * f t‖ ≤ ω⁻¹^m * C := by
    let z := Complex.I * (ω : ℂ)
    let E (t : ℝ) := Complex.exp (z * t)
    let J (r : ℕ) := ∫ t in a..b, E t * F r t
    have ce : Continuous E := by unfold E; fun_prop
    have de (t : ℝ) : HasDerivAt E (z * E t) t := by
      have h := (((hasDerivAt_id' t).ofReal_comp).const_mul z).cexp
      simpa [E, mul_comm] using h
    have recu (r : ℕ) (hr : r < m) : ‖J (r+1)‖ = ω * ‖J r‖ := by
      have d (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt (F r) (F (r+1) x) x := by
        rw [uIcc_of_le hab.le] at hx
        unfold F
        rw [Function.iterate_succ_apply']
        exact (df r hr x hx).hasDerivAt
      have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
        (a := a) (b := b) (u := E) (v := F r) (u' := fun x => z * E x) (v' := F (r+1))
        (fun x _ => (de x).hasDerivWithinAt) (fun x hx => (d x hx).hasDerivWithinAt)
        ((continuous_const.mul ce).intervalIntegrable a b)
        ((cf (r+1) hr).intervalIntegrable_of_Icc hab.le)
      have ea : F r a = 0 := (bd r hr).1
      have eb : F r b = 0 := (bd r hr).2
      simp only [ea, eb, mul_zero, sub_zero, zero_sub, mul_assoc,
        intervalIntegral.integral_const_mul] at e
      have ej : J (r+1) = -(z * J r) := e
      rw [ej, norm_neg, norm_mul, show ‖z‖ = ω by simp [z, abs_of_pos hω]]
    have iden (r : ℕ) (hr : r ≤ m) : ‖J 0‖ = ω⁻¹^r * ‖J r‖ := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [ih (by omega), recu r hr, pow_succ, mul_assoc, ← mul_assoc ω⁻¹,
          inv_mul_cancel₀ hω.ne', one_mul]
    change ‖J 0‖ ≤ _
    rw [iden m le_rfl]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold J C
    apply (intervalIntegral.norm_integral_le_integral_norm hab.le).trans
    apply le_of_eq
    apply intervalIntegral.integral_congr
    intro x _
    simp [E, z, Complex.norm_exp]
  refine ⟨bound, ?_⟩
  intro d c ω hm hc hw
  have hsum := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left
    ((c^2)⁻¹)).mul_right C
  apply Summable.of_norm_bounded_eventually_nat hsum
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  obtain ⟨hp, he⟩ := hw k hk
  apply (bound _ hp).trans
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hab.le (fun _ _ => norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ hC
  rw [inv_pow, hm, Nat.mul_comm, pow_mul, one_div, ← mul_inv, ← mul_pow]
  have kp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  rw [← one_div, ← one_div ((c * (k : ℝ))^2)]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) he 2)
