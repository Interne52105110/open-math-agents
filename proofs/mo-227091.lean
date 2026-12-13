import OMAStatements.S_mo_227091
import Mathlib

/-!
Cancel the positive exponential and compare the affine equation at zero
and one. Differentiate the explicit quotient using the square of the root.
-/

open OMA.S_mo_227091 in
theorem OMA.solution : type_of% @OMA.S_mo_227091.main := by
  constructor
  · intro A B k θ σ μ t ha hb
    let F := fun x => cirAnsatz A B t x
    have dx (x) : HasDerivAt F (F x * (-B t)) x := by
      simpa [F, cirAnsatz] using
        (((hasDerivAt_id' x).const_mul (B t)).const_sub (-A t)).exp
    have dxx : deriv F = fun x => F x * (-B t) := funext fun x => (dx x).deriv
    have dt (x) : deriv (fun s => cirAnsatz A B s x) t =
        F x * (-deriv A t - deriv B t * x) :=
      (ha.hasDerivAt.neg.sub (hb.hasDerivAt.mul_const x)).exp.deriv
    have red (x : ℝ) :
        (deriv (fun s => cirAnsatz A B s x) t =
          k * (θ - x) * deriv F x + 1 / 2 * σ ^ 2 * x * deriv (deriv F) x - μ * x * F x) ↔
        -deriv A t - deriv B t * x =
          k * (θ - x) * (-B t) + 1 / 2 * σ ^ 2 * x * B t ^ 2 - μ * x := by
      rw [dt, dxx, ((dx x).mul_const (-B t)).deriv]
      have h : F x ≠ 0 := (Real.exp_pos _).ne'
      refine Iff.trans ?_ (mul_right_inj' h)
      apply iff_of_eq
      congr 1
      ring
    constructor
    · intro h
      have h0 := (red 0).mp (h 0)
      have h1 := (red 1).mp (h 1)
      constructor <;> linarith
    · rintro ⟨h, g⟩ x
      apply (red x).mpr
      rw [h, g]
      ring
  · intro k σ μ hp hn
    refine ⟨by simp [cirB], ?_⟩
    intro t ht
    let g := Real.sqrt (k ^ 2 + 2 * σ ^ 2 * μ)
    have hg : 0 < g := Real.sqrt_pos.mpr hp
    have sq : g ^ 2 = k ^ 2 + 2 * σ ^ 2 * μ := Real.sq_sqrt hp.le
    have hk : 0 ≤ g + k := by nlinarith
    let u := fun s => Real.exp (g * s) - 1
    have hu : 0 ≤ u t := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hg.le ht))
    have den : 0 < (g + k) * u t + 2 * g := by positivity
    have du : HasDerivAt u ((u t + 1) * g) t := by
      simpa [u] using (((hasDerivAt_id' t).const_mul g).exp.sub_const 1)
    have dq := (du.const_mul (2 * μ)).div
      ((du.const_mul (g + k)).add_const (2 * g)) den.ne'
    change HasDerivAt (fun s => 2 * μ * u s / ((g + k) * u s + 2 * g))
      (-k * (2 * μ * u t / ((g + k) * u t + 2 * g)) -
        1 / 2 * σ ^ 2 * (2 * μ * u t / ((g + k) * u t + 2 * g)) ^ 2 + μ) t
    have e : -k * (2 * μ * u t / ((g + k) * u t + 2 * g)) -
        1 / 2 * σ ^ 2 * (2 * μ * u t / ((g + k) * u t + 2 * g)) ^ 2 + μ =
        (2 * μ * ((u t + 1) * g) * ((g + k) * u t + 2 * g) -
          2 * μ * u t * ((g + k) * ((u t + 1) * g))) / ((g + k) * u t + 2 * g) ^ 2 := by
      field_simp
      linear_combination μ * (u t) ^ 2 * sq
    rw [e]
    exact dq
