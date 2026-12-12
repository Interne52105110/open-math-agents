import OMAStatements.S_mo_36336
import Mathlib

/-!
The reciprocal conjugate contributes a factor of one. Choose the integer
parameter beyond the exponential threshold and use the quadratic formula.
-/

open OMA.S_mo_36336 in
theorem OMA.solution : type_of% @OMA.S_mo_36336.main := by
  have aux (u : ℝ) (hu : 1 < u) :
      max 1 |u| = u ∧ max 1 |u⁻¹| = 1 := by
    have hp : 0 < u := by linarith
    rw [abs_of_pos hp, abs_of_pos (inv_pos.mpr hp), max_eq_right hu.le,
      max_eq_left (inv_le_one_of_one_le₀ hu.le)]
    exact ⟨rfl,rfl⟩
  constructor
  · intro u s hu hs v w hv
    have hp : 0 < u := by linarith
    have hi := inv_le_one_of_one_le₀ hu.le
    have hl := Real.log_pos hu
    rcases hs with rfl | rfl <;>
      rcases hv with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
      simp [quadMahler, abs_of_pos hp, Real.log_inv, abs_of_pos hl,
        max_eq_right hu.le, max_eq_left hi, Real.exp_log hp]
  · intro c C hc hC
    obtain ⟨t,ht⟩ := exists_nat_gt (max 1 (Real.exp (Real.log C / (1-c))))
    obtain ⟨h1,h2⟩ := max_lt_iff.mp ht
    have ht1 : 1 < t := by exact_mod_cast h1
    refine ⟨t,ht1.le,?_⟩
    let a := Real.sqrt ((t : ℝ)^2 + 4)
    let u := ((t : ℝ) + a) / 2
    let v := ((t : ℝ) - a) / 2
    have ha : a^2 = (t : ℝ)^2 + 4 := Real.sq_sqrt (by positivity)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have htu : (t : ℝ) ≤ u := by unfold u; nlinarith
    have hu := h1.trans_le htu
    have hp : 0 < u := by linarith
    have hv : v = -u⁻¹ := by
      rw [← neg_eq_iff_eq_neg, ← one_div, eq_div_iff hp.ne']
      unfold v u
      nlinarith
    have hq : quadMahler u v = u := by
      rw [quadMahler, hv, abs_neg, (aux u hu).1, (aux u hu).2, mul_one]
    refine ⟨?_,hv,hu,hq.trans (Real.exp_log hp).symm,?_⟩
    · change u^2 - (t : ℝ) * u - 1 = 0
      unfold u
      nlinarith
    · have hl := (div_lt_iff₀ (by linarith : 0 < 1-c)).mp
        ((Real.lt_log_iff_exp_lt hp).mpr (h2.trans_le htu))
      change C * Real.exp (c * Real.log u) < quadMahler u v
      rw [hq, ← Real.exp_log hC, ← Real.exp_add, ← Real.lt_log_iff_exp_lt hp]
      linarith
