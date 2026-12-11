import OMAStatements.S_mo_100223
import Mathlib

/-!
Suppose such a seminorm `q` exists, with constants `K, C` and, for `k = K + 1`, the constant `D`.
Test on `f(t) = sin (c t)` with `c = 2 π (n + 1)`: the derivatives of order `j ≤ K` are bounded
by `c ^ j ≤ c ^ K`, so `q f ≤ C c ^ K`, while the derivative of order `K + 1` reaches `c ^ (K + 1)`
in absolute value at some point. Hence `c ^ (K + 1) ≤ |D| C c ^ K`, that is `c ≤ |D| C`, which
fails for `n` large.
-/

open OMA.S_mo_100223 in
theorem OMA.solution : type_of% @OMA.S_mo_100223.main := by
  rintro ⟨q, ⟨K, C, hC⟩, hk⟩
  obtain ⟨D, hD⟩ := hk (K + 1)
  have hu : ∃ u : ℝ, |iteratedDeriv (K + 1) Real.sin u| = 1 := by
    rcases Nat.even_or_odd' (K + 1) with ⟨k, hk' | hk'⟩
    · refine ⟨Real.pi / 2, ?_⟩
      rw [hk', Real.iteratedDeriv_even_sin]
      simp
    · refine ⟨0, ?_⟩
      rw [hk', Real.iteratedDeriv_odd_sin]
      simp
  obtain ⟨u, hu⟩ := hu
  obtain ⟨n, hn⟩ := exists_nat_gt (|D| * C)
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (n : ℝ) * 1 ≤ n * (2 * Real.pi) := mul_le_mul_of_nonneg_left hpi hn0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((n : ℝ) + 1) * (2 * Real.pi) := ⟨_, rfl⟩
  have hc1 : (1 : ℝ) ≤ c := by
    rw [hc]
    linarith
  have hcn : |D| * C < c := by
    rw [hc]
    linarith
  have hc0 : (0 : ℝ) ≤ c := by linarith
  have hcne : c ≠ 0 := by
    intro h0
    linarith
  have hcd : ∀ m : WithTop ℕ∞, ContDiff ℝ m (fun t : ℝ => Real.sin (c * t)) :=
    fun m => Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hper : Function.Periodic (fun t : ℝ => Real.sin (c * t)) 1 := by
    intro t
    have e : c * (t + 1) = c * t + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hc]
      push_cast
      ring
    show Real.sin (c * (t + 1)) = Real.sin (c * t)
    rw [e, Real.sin_add_nat_mul_two_pi]
  have hmem : (fun t : ℝ => Real.sin (c * t)) ∈ V := ⟨hcd _, hper⟩
  have hder : ∀ (j : ℕ) (t : ℝ), iteratedDeriv j (fun t : ℝ => Real.sin (c * t)) t =
      c ^ j * iteratedDeriv j Real.sin (c * t) :=
    fun j t => congrFun (iteratedDeriv_comp_const_mul Real.contDiff_sin c) t
  have hq : q ⟨_, hmem⟩ ≤ C * c ^ K := by
    refine hC ⟨_, hmem⟩ (c ^ K) fun j hj t => ?_
    show |iteratedDeriv j (fun t : ℝ => Real.sin (c * t)) t| ≤ c ^ K
    rw [hder, abs_mul, abs_of_nonneg (pow_nonneg hc0 j)]
    calc c ^ j * |iteratedDeriv j Real.sin (c * t)| ≤ c ^ j * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_sin_le_one j (c * t))
            (pow_nonneg hc0 j)
      _ = c ^ j := mul_one _
      _ ≤ c ^ K := pow_le_pow_right₀ hc1 hj
  have e3 : c * (u / c) = u := by
    rw [mul_comm, div_mul_cancel₀ u hcne]
  have e2 : |iteratedDeriv (K + 1) (fun t : ℝ => Real.sin (c * t)) (u / c)| = c ^ (K + 1) := by
    rw [hder, e3, abs_mul, hu, mul_one, abs_of_nonneg (pow_nonneg hc0 _)]
  have hlow : c ^ (K + 1) ≤ D * q ⟨_, hmem⟩ :=
    calc c ^ (K + 1) = |iteratedDeriv (K + 1) (fun t : ℝ => Real.sin (c * t)) (u / c)| :=
          e2.symm
      _ ≤ D * q ⟨_, hmem⟩ := hD ⟨_, hmem⟩ (u / c)
  have hq0 : 0 ≤ q ⟨_, hmem⟩ := apply_nonneg q _
  have h1 : D * q ⟨_, hmem⟩ ≤ |D| * (C * c ^ K) :=
    (mul_le_mul_of_nonneg_right (le_abs_self D) hq0).trans
      (mul_le_mul_of_nonneg_left hq (abs_nonneg D))
  have hpos : 0 < c ^ K := pow_pos (by linarith) K
  have h2 : c * c ^ K ≤ (|D| * C) * c ^ K := by
    rw [← pow_succ']
    linarith
  have h3 := le_of_mul_le_mul_right h2 hpos
  linarith
