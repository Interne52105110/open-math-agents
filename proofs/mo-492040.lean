import OMAStatements.S_mo_492040
import Mathlib

/-!
Take f x = x ^ 2, g x = -(x ^ 2 - 1) ^ 2 and start at 0. The zeros of g are 1 and -1, where f equals 1.
The loss is w * (x ^ 2 - 1) ^ 2 - x ^ 2, which drops below its value at 1 or -1 just outside of them.
Its derivative vanishes at 0, so the gradient iteration stays at 0, which is not a zero of g.
-/

theorem OMA.solution : type_of% @OMA.S_mo_492040.main := by
  have hloss : ∀ w x : ℝ, OMA.S_mo_492040.loss (fun x => x ^ 2) (fun x => -(x ^ 2 - 1) ^ 2) w x
      = w * (x ^ 2 - 1) ^ 2 - x ^ 2 := by
    intro w x
    unfold OMA.S_mo_492040.loss
    ring
  have hfun : ∀ w : ℝ, OMA.S_mo_492040.loss (fun x => x ^ 2) (fun x => -(x ^ 2 - 1) ^ 2) w
      = fun x => w * (x ^ 2 - 1) ^ 2 - x ^ 2 := fun w => funext (hloss w)
  have hd : ∀ w : ℝ,
      deriv (OMA.S_mo_492040.loss (fun x => x ^ 2) (fun x => -(x ^ 2 - 1) ^ 2) w) 0 = 0 := by
    intro w
    rw [hfun w]
    have h1 := hasDerivAt_pow 2 (0:ℝ)
    have h3 := (((h1.sub_const 1).pow 2).const_mul w).sub h1
    exact h3.deriv.trans (by norm_num)
  have hzero : ∀ y : ℝ, -(y ^ 2 - 1) ^ 2 = 0 → y ^ 2 = 1 := by
    intro y hy
    have h := (pow_eq_zero_iff (n := 2) (by norm_num)).mp (neg_eq_zero.mp hy)
    linarith
  have hnomin : ∀ w : ℝ, 0 < w → ∀ z : ℝ, z ^ 2 = 1 →
      ¬ IsLocalMin (fun x : ℝ => w * (x ^ 2 - 1) ^ 2 - x ^ 2) z := by
    intro w hw z hz hmin
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmin
    have hδpos : 0 < min (ε / 2) (min 1 (1 / (9 * w))) :=
      lt_min (by linarith) (lt_min one_pos (by positivity))
    have hδε : min (ε / 2) (min 1 (1 / (9 * w))) < ε :=
      (min_le_left _ _).trans_lt (by linarith)
    have hδ1 : min (ε / 2) (min 1 (1 / (9 * w))) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hδw' : min (ε / 2) (min 1 (1 / (9 * w))) ≤ 1 / (9 * w) :=
      (min_le_right _ _).trans (min_le_right _ _)
    generalize min (ε / 2) (min 1 (1 / (9 * w))) = δ at hδpos hδε hδ1 hδw'
    have hδw : w * δ * 9 ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hδw'
      linarith
    have h9 : (2 + δ) ^ 2 ≤ 9 := by nlinarith
    have hmain : w * δ * (2 + δ) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hw.le hδpos.le]
    have habs : |z| = 1 := by
      have h := sq_abs z
      nlinarith [abs_nonneg z]
    have hdist : dist (z * (1 + δ)) z < ε := by
      rw [Real.dist_eq, show z * (1 + δ) - z = z * δ by ring, abs_mul, abs_of_pos hδpos, habs,
        one_mul]
      exact hδε
    have h : w * (z ^ 2 - 1) ^ 2 - z ^ 2 ≤ w * ((z * (1 + δ)) ^ 2 - 1) ^ 2 - (z * (1 + δ)) ^ 2 :=
      hball hdist
    have hx2 : (z * (1 + δ)) ^ 2 = (1 + δ) ^ 2 := by rw [mul_pow, hz, one_mul]
    rw [hx2, hz] at h
    have key : δ * (w * δ * (2 + δ) ^ 2 - (2 + δ)) < 0 :=
      mul_neg_of_pos_of_neg hδpos (by linarith)
    nlinarith [key]
  refine ⟨fun x => x ^ 2, fun x => -(x ^ 2 - 1) ^ 2, 0, by fun_prop, by fun_prop,
    fun x => sq_nonneg x, fun x => neg_nonpos.mpr (sq_nonneg _), ⟨1, by norm_num, ?_⟩, ?_, ?_⟩
  · intro y hy
    have h1 := hzero y hy
    show y ^ 2 ≤ 1 ^ 2
    rw [h1]
    norm_num
  · intro w hw z hz
    rw [hfun w]
    exact hnomin w hw z (hzero z hz)
  · rintro w η x - - hx0 hstep ⟨z, hz, hlim⟩
    have hx : ∀ k, x k = 0 := by
      intro k
      induction k with
      | zero => exact hx0
      | succ k ih => rw [hstep k, ih, hd, mul_zero, sub_zero]
    have hxc : x = fun _ => 0 := funext hx
    rw [hxc] at hlim
    have hz0 : z = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
    have h := hzero z hz
    rw [hz0] at h
    norm_num at h
