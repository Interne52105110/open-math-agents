import OMAStatements.S_mo_312891
import Mathlib

/-!
Integrate the Harnack bound at time the reciprocal eigenvalue with delay π².
The first k+1 terms of the heat trace are each at least exp(-1).
Square the resulting counting estimate.
-/

open OMA.S_mo_312891 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_312891.main := by
  intro n X _ _ μ _ K e diam pos mass har tr mono _ he k hk
  have hp := he.trans_le (mono hk)
  let t := (e k)⁻¹
  have ht : 0 < t := inv_pos.mpr hp
  have hs : 0 < Real.pi^2 := by positivity
  let A := (1 + Real.pi^2 * e k)^n
  have ha : 0 ≤ A := by unfold A; positivity
  let B := Real.sqrt A * Real.exp (1/4)
  have hu (x : X) : K t x x ≤ B := by
    obtain ⟨hi,hm⟩ := mass (t+Real.pi^2) (by positivity) x
    have hh : ∀ y, K t x x ≤ B * K (t+Real.pi^2) x y := by
      intro y
      have hh := har t (Real.pi^2) ht hs x y
      have hr : Real.pi^2 / t = Real.pi^2 * e k := div_inv_eq_mul _ _
      rw [hr] at hh
      refine hh.trans (mul_le_mul_of_nonneg_right ?_ (pos _ (by positivity) x y))
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      rw [Real.exp_le_exp, div_le_iff₀ (by positivity)]
      nlinarith [diam x y, dist_nonneg (x := x) (y := y)]
    have hi' := integral_mono (integrable_const (K t x x) (μ := μ)) (hi.const_mul B) hh
    rw [integral_const_mul, hm] at hi'
    simpa using hi'
  obtain ⟨hi,htr⟩ := tr t ht
  have hu' : (∫ x, K t x x ∂μ) ≤ B := by
    simpa using integral_mono hi (integrable_const B) hu
  have hl : ((k : ℝ)+1) * Real.exp (-1) ≤ B := by
    refine le_trans ?_ ((sum_le_hasSum (Finset.range (k+1))
      (fun j _ => (Real.exp_pos _).le) htr).trans hu')
    calc
      _ = ∑ _j ∈ Finset.range (k+1), Real.exp (-1) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        have ht' : t * e k = 1 := inv_mul_cancel₀ hp.ne'
        rw [Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left hj' ht.le]
  have hb : (k : ℝ)+1 ≤ Real.sqrt A * Real.exp (5/4) := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-1))
    rw [mul_assoc, ← Real.exp_add, show (5:ℝ)/4 + -1 = 1/4 by norm_num]
    exact hl
  have hh := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow, Real.sq_sqrt ha, sq (Real.exp _), ← Real.exp_add,
    show (5:ℝ)/4 + 5/4 = 5/2 by norm_num, mul_comm A] at hh
  exact hh
