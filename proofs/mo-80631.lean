import OMAStatements.S_mo_80631
import Mathlib

/-!
Integrate the derivative of the Gaussian weight times u times its derivative.
The derivative cannot vanish everywhere, so its weighted square has positive integral.
-/

open Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_80631.main := by
  intro u v w l hu hv _ h0 h1 hn he
  let g := fun x : ℝ => Real.exp (-x ^ 2 / 2)
  have cg : Continuous g := by unfold g; fun_prop
  have cu : ContinuousOn u (Icc 0 1) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc 0 1) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have ca : ContinuousOn (fun x => g x * v x ^ 2) (Icc 0 1) :=
    cg.continuousOn.mul (cv.pow 2)
  have cb : ContinuousOn (fun x => g x * u x ^ 2) (Icc 0 1) :=
    cg.continuousOn.mul (cu.pow 2)
  have ia := ca.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have ib : IntervalIntegrable (fun x => l * (g x * u x ^ 2)) volume 0 1 := (continuousOn_const (c := l) |>.mul cb).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => g t * u t * v t)
      (g x * v x ^ 2 - l * (g x * u x ^ 2)) x := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have hg : HasDerivAt g (g x * (-x)) x := by
      have h := (((hasDerivAt_id' x).pow 2).neg.div_const 2).exp
      change HasDerivAt g (g x * (-((2 : ℕ) * x ^ (2 - 1) * 1) / 2)) x at h
      rw [show -((2 : ℕ) * x ^ (2 - 1) * 1) / (2 : ℝ) = -x by ring] at h
      exact h
    have h := (hg.mul (hu x hx)).mul (hv x hx)
    have hval : g x * v x ^ 2 - l * (g x * u x ^ 2) =
        (g x * (-x) * u x + g x * v x) * v x + g x * u x * w x := by
      linear_combination -g x * u x * he x hx
    rw [hval]
    exact h
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ia.sub ib)
  rw [intervalIntegral.integral_sub ia ib, intervalIntegral.integral_const_mul,
    h1, h0, mul_zero, mul_zero, zero_mul, zero_mul, sub_zero, sub_eq_zero] at eq
  refine ⟨eq, ?_⟩
  have hnz : ∃ x ∈ Icc (0 : ℝ) 1, v x ≠ 0 := by
    by_contra! hz
    obtain ⟨x, hx, hne⟩ := hn
    have hd0 : ∀ t ∈ uIcc 0 x, HasDerivAt u 0 t := by
      rw [uIcc_of_le hx.1]
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
      exact hz t ht' ▸ hu t ht'
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd0
      (intervalIntegrable_const (μ := volume))
    apply hne
    simpa [h0] using hh.symm
  obtain ⟨x, hx, hne⟩ := hnz
  have hp := intervalIntegral.integral_pos zero_lt_one ca
    (fun t _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    ⟨x, hx, mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hne)⟩
  rw [eq] at hp
  exact pos_of_mul_pos_left hp (intervalIntegral.integral_nonneg zero_le_one
    fun t _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
