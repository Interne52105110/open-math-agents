import OMAStatements.S_mo_319735
import Mathlib

/-!
The hypotheses allow a jump at time zero. Set the amplitude of the
decaying sine mode to zero there. Its totalized derivative vanishes
at this minimum, yet the time derivative has positive squared integral.
-/

open Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319735.main) := by
  intro h
  obtain ⟨C, _, hc⟩ := h 1 zero_lt_one 2 (by norm_num)
  let a (t : ℝ) := if t = 0 then (0 : ℝ) else Real.exp (-2 * t)
  have a0 : a 0 = 0 := if_pos rfl
  have da (t : ℝ) : deriv a t = -2 * a t := by
    by_cases ht : t = 0
    · subst t
      have hm : IsLocalMin a 0 := by
        apply Filter.Eventually.of_forall
        intro s
        change a 0 ≤ a s
        rw [a0]
        unfold a
        split
        · exact le_rfl
        · exact (Real.exp_pos _).le
      rw [hm.deriv_eq_zero, a0, mul_zero]
    · have he : a =ᶠ[nhds t] (fun s => Real.exp (-2 * s)) := by
        filter_upwards [eventually_ne_nhds ht] with s hs
        exact if_neg hs
      have hd := (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp.congr_of_eventuallyEq he).deriv
      rw [hd, show a t = Real.exp (-2 * t) from if_neg ht, mul_one, mul_comm]
  let u (t x y : ℝ) := a t * Real.sin x * Real.sin y
  have dt (t x y : ℝ) : deriv (fun s => u s x y) t =
      -2 * a t * Real.sin x * Real.sin y := by
    unfold u
    rw [deriv_mul_const_field, deriv_mul_const_field, da]
  have lap (t x y : ℝ) :
      deriv (fun r => deriv (fun s => u t s y) r) x +
      deriv (fun r => deriv (fun s => u t x s) r) y =
      -2 * a t * Real.sin x * Real.sin y := by
    unfold u
    simp only [deriv_mul_const_field, deriv_const_mul_field, Real.deriv_sin, Real.deriv_cos]
    ring
  have bd (t x y : ℝ) (hb : x = 0 ∨ x = Real.pi ∨ y = 0 ∨ y = Real.pi) :
      u t x y = 0 := by
    rcases hb with rfl | rfl | rfl | rfl <;> simp [u]
  have e := hc u (fun t x y => by rw [dt, lap, sub_self]) bd
  have hs : 0 < ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 2 := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ Real.pi_pos
    · exact (Real.continuous_sin.pow 2).intervalIntegrable _ _
    · exact fun x hx => pow_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) _
  have ht : 0 < ∫ t in (0 : ℝ)..1, (-2 * a t) ^ 2 := by
    have eq : (∫ t in (0 : ℝ)..1, (-2 * a t) ^ 2) =
        ∫ t in (0 : ℝ)..1, (-2 * Real.exp (-2 * t)) ^ 2 := by
      apply intervalIntegral.integral_congr_uIoo
      intro t ht
      rw [Set.uIoo_of_lt zero_lt_one] at ht
      dsimp only
      rw [show a t = Real.exp (-2 * t) from if_neg ht.1.ne']
    rw [eq]
    apply intervalIntegral.intervalIntegral_pos_of_pos _ _ zero_lt_one
    · exact (show Continuous (fun t : ℝ => (-2 * Real.exp (-2 * t)) ^ 2) by fun_prop).intervalIntegrable _ _
    · intro t
      exact sq_pos_of_ne_zero (mul_ne_zero (by norm_num) (Real.exp_pos _).ne')
  have hp : 0 < ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
      |-2 * a t * Real.sin x * Real.sin y| ^ (2 : ℝ) := by
    simp only [Real.rpow_two, sq_abs]
    simp_rw [show ∀ t x y : ℝ, (-2 * a t * Real.sin x * Real.sin y) ^ 2 =
      (-2 * a t) ^ 2 * Real.sin x ^ 2 * Real.sin y ^ 2 from
      fun t x y => by rw [mul_pow, mul_pow (-2 * a t)]]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    exact mul_pos (mul_pos ht hs) hs
  have hz (x y : ℝ) : u 0 x y = 0 := by simp [u, a0]
  simp only [dt, lap, hz] at e
  have hr := Real.rpow_pos_of_pos hp (1 / 2 : ℝ)
  have hzint : (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
      |(0 : ℝ)| ^ (2 : ℝ)) = 0 := by norm_num
  rw [hzint, Real.zero_rpow (by norm_num), mul_zero] at e
  exact (not_le_of_gt (add_pos hr hr)) e
