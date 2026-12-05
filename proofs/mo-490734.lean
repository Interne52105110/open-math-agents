import OMAStatements.S_mo_490734
import Mathlib

/-!
Part 1: `u t x = sin t * sin x` with `σ = 1`, zero coefficients and the forcing
`c = cos t * sin x + sin t * sin x / 2`; at `t = 0` the solution vanishes identically while at
`t = π / 2` it has a sign change, so crossings increase.
Part 2: absorb the forcing into the zeroth-order coefficient `b + c / u`, which is bounded by the
relative bound on `c` (and `c` vanishes where `u` does), then apply the homogeneous principle.
-/

theorem OMA.solution : type_of% @OMA.S_mo_490734.main := by
  unfold OMA.S_mo_490734.Bounded OMA.S_mo_490734.ClassicalDerivs OMA.S_mo_490734.Equation
    OMA.S_mo_490734.NonIncreasingCrossings OMA.S_mo_490734.Crossings
  refine ⟨?_, ?_⟩
  · have hd_t : ∀ t x, deriv (fun s => Real.sin s * Real.sin x) t = Real.cos t * Real.sin x :=
      fun t x => ((Real.hasDerivAt_sin t).mul_const _).deriv
    have hd_x : ∀ t, deriv (fun x => Real.sin t * Real.sin x) = fun x => Real.sin t * Real.cos x :=
      fun t => funext fun x => ((Real.hasDerivAt_sin x).const_mul _).deriv
    have hd_xx : ∀ t x, deriv (fun x => Real.sin t * Real.cos x) x = Real.sin t * (-Real.sin x) :=
      fun t x => ((Real.hasDerivAt_cos x).const_mul _).deriv
    refine ⟨1, fun t x => Real.sin t * Real.sin x, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
      fun t x => Real.cos t * Real.sin x + 1 / 2 * (Real.sin t * Real.sin x), one_pos,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨1, fun t x => ?_⟩
      show |Real.sin t * Real.sin x| ≤ 1
      rw [abs_mul]
      exact mul_le_one₀ (Real.abs_sin_le_one t) (abs_nonneg _) (Real.abs_sin_le_one x)
    · exact ⟨0, fun _ _ => by simp⟩
    · exact ⟨0, fun _ _ => by simp⟩
    · exact ⟨0, fun _ _ => by simp⟩
    · refine ⟨2, fun t x => ?_⟩
      show |Real.cos t * Real.sin x + 1 / 2 * (Real.sin t * Real.sin x)| ≤ 2
      have h1 : |Real.cos t * Real.sin x| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (Real.abs_cos_le_one t) (abs_nonneg _) (Real.abs_sin_le_one x)
      have h2 : |Real.sin t * Real.sin x| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (Real.abs_sin_le_one t) (abs_nonneg _) (Real.abs_sin_le_one x)
      calc |Real.cos t * Real.sin x + 1 / 2 * (Real.sin t * Real.sin x)|
          ≤ |Real.cos t * Real.sin x| + |1 / 2 * (Real.sin t * Real.sin x)| := abs_add_le _ _
        _ = |Real.cos t * Real.sin x| + 1 / 2 * |Real.sin t * Real.sin x| := by
          rw [abs_mul (1 / 2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ ≤ 2 := by linarith
    · intro t x
      refine ⟨?_, ?_, ?_⟩
      · exact ((Real.hasDerivAt_sin t).mul_const (Real.sin x)).differentiableAt
      · show DifferentiableAt ℝ (fun x => Real.sin t * Real.sin x) x
        exact ((Real.hasDerivAt_sin x).const_mul (Real.sin t)).differentiableAt
      · show DifferentiableAt ℝ (deriv (fun x => Real.sin t * Real.sin x)) x
        rw [hd_x]
        exact ((Real.hasDerivAt_cos x).const_mul (Real.sin t)).differentiableAt
    · intro t x
      show deriv (fun s => Real.sin s * Real.sin x) t =
        1 ^ 2 / 2 * deriv (deriv (fun x => Real.sin t * Real.sin x)) x +
          0 * deriv (fun x => Real.sin t * Real.sin x) x + 0 * (Real.sin t * Real.sin x) +
          (Real.cos t * Real.sin x + 1 / 2 * (Real.sin t * Real.sin x))
      rw [hd_t, hd_x, hd_xx]
      ring
    · intro t x
      refine ⟨?_, ?_, ?_⟩
      · show Real.sin t * Real.sin (-x) = -(Real.sin t * Real.sin x)
        rw [Real.sin_neg]
        ring
      · exact neg_zero.symm
      · show Real.cos t * Real.sin (-x) + 1 / 2 * (Real.sin t * Real.sin (-x)) =
          -(Real.cos t * Real.sin x + 1 / 2 * (Real.sin t * Real.sin x))
        rw [Real.sin_neg]
        ring
    · intro t x
      refine ⟨differentiableAt_const _, ?_⟩
      show deriv (fun s => Real.sin s * Real.sin x) t =
        1 ^ 2 / 2 * deriv (deriv (fun x => Real.sin t * Real.sin x)) x +
          deriv (fun y => (0 : ℝ) * (Real.sin t * Real.sin y)) x +
          (Real.cos t * Real.sin x + 1 / 2 * (Real.sin t * Real.sin x))
      have hz : deriv (fun y => (0 : ℝ) * (Real.sin t * Real.sin y)) x = 0 := by simp
      rw [hz, hd_t, hd_x, hd_xx]
      ring
    · intro h
      have hc : ∃ y : Fin (1 + 1) → ℝ, StrictMono y ∧ ∀ i : Fin 1,
          Real.sin (Real.pi / 2) * Real.sin (y i.castSucc) *
            (Real.sin (Real.pi / 2) * Real.sin (y i.succ)) < 0 := by
        refine ⟨![-(Real.pi / 2), Real.pi / 2], ?_, ?_⟩
        · rw [Fin.strictMono_iff_lt_succ]
          intro i
          obtain rfl := Subsingleton.elim i 0
          show -(Real.pi / 2) < Real.pi / 2
          linarith [Real.pi_pos]
        · intro i
          obtain rfl := Subsingleton.elim i 0
          show Real.sin (Real.pi / 2) * Real.sin (-(Real.pi / 2)) *
            (Real.sin (Real.pi / 2) * Real.sin (Real.pi / 2)) < 0
          rw [Real.sin_neg, Real.sin_pi_div_two]
          norm_num
      obtain ⟨y, -, hy⟩ := h 0 (Real.pi / 2) le_rfl (by positivity) 1 hc
      have := hy 0
      simp at this
  · rintro σ u a b c - - ⟨Mb, hMb⟩ - hEq ⟨K, hK⟩ hprinciple
    apply hprinciple (fun t x => b t x + c t x / u t x)
    · refine ⟨Mb + |K|, fun t x => ?_⟩
      show |b t x + c t x / u t x| ≤ Mb + |K|
      have h1 : |c t x / u t x| ≤ |K| := by
        by_cases hu : u t x = 0
        · rw [hu, div_zero, abs_zero]
          exact abs_nonneg K
        · rw [abs_div, div_le_iff₀ (abs_pos.mpr hu)]
          exact (hK t x).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _))
      calc |b t x + c t x / u t x| ≤ |b t x| + |c t x / u t x| := abs_add_le _ _
        _ ≤ Mb + |K| := add_le_add (hMb t x) h1
    · intro t x
      rw [hEq t x]
      show σ ^ 2 / 2 * deriv (deriv (u t)) x + a t x * deriv (u t) x + b t x * u t x + c t x =
        σ ^ 2 / 2 * deriv (deriv (u t)) x + a t x * deriv (u t) x +
          (b t x + c t x / u t x) * u t x + 0
      by_cases hu : u t x = 0
      · have hc : c t x = 0 := by
          have := hK t x
          rw [hu, abs_zero, mul_zero] at this
          exact abs_nonpos_iff.mp this
        rw [hu, hc]
        ring
      · rw [add_mul, div_mul_cancel₀ _ hu]
        ring
