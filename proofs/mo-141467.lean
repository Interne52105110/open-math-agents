import OMAStatements.S_mo_141467
import Mathlib

/-!
For the homogeneous equation, the derivative of x times the square of y
vanishes. For the adjoint, a nonnegative bump would make t times g(t²)
decreasing. This function vanishes at both ends, contradicting its
strictly negative derivative at zero.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141467.main) := by
  intro h
  have ker : ∀ y : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) y →
      (∀ x, x * deriv y x + (1 / 2 : ℝ) * y x = 0) → ∀ x, y x = 0 := by
    intro y hy he x
    have dy := hy.differentiable (by simp)
    let F : ℝ → ℝ := fun t => t * (y t * y t)
    have dF (t : ℝ) : HasDerivAt F 0 t := by
      have d := (dy t).hasDerivAt
      have hval : 1 * (y t * y t) + t * (deriv y t * y t + y t * deriv y t) = 0 := by
        linear_combination 2 * y t * he t
      rw [← hval]
      exact (hasDerivAt_id' t).mul (d.mul d)
    have hx := is_const_of_deriv_eq_zero (f := F)
      (fun t => (dF t).differentiableAt) (fun t => (dF t).deriv) x 0
    by_cases hz : x = 0
    · subst x
      linarith [he 0]
    · simp [F, hz] at hx
      exact hx
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨g, hg, hc, he⟩ := h ker f f.contDiff f.hasCompactSupport
  have dg := hg.differentiable (by simp)
  let F : ℝ → ℝ := fun t => t * g (t * t)
  have dF (t : ℝ) : HasDerivAt F (-2 * f (t * t)) t := by
    have d := hasDerivAt_id' t
    have ds : HasDerivAt (fun x : ℝ => x * x) (1 * t + t * 1) t := d.mul d
    have dc : HasDerivAt (fun x : ℝ => g (x * x))
        (deriv g (t * t) * (1 * t + t * 1)) t :=
      HasDerivAt.comp (h := fun x : ℝ => x * x) t (dg (t * t)).hasDerivAt ds
    have hval : 1 * g (t * t) + t * (deriv g (t * t) * (1 * t + t * 1)) =
        -2 * f (t * t) := by
      linear_combination -2 * he (t * t)
    rw [← hval]
    exact d.mul dc
  have mono : Antitone F := antitone_of_deriv_nonpos
    (fun t => (dF t).differentiableAt) fun t => by
      rw [(dF t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) f.nonneg
  obtain ⟨B, hB⟩ := (show IsCompact (tsupport g) from hc).bddAbove
  have eq : F = fun _ => 0 := by
    funext t
    let r := max |t| (|B| + 1)
    have hr : |t| ≤ r := le_max_left _ _
    have hb : |B| + 1 ≤ r := le_max_right _ _
    have hbr : B < r * r := by nlinarith [le_abs_self B, abs_nonneg B]
    have gz : g (r * r) = 0 := by
      by_contra hn
      exact hbr.not_ge (hB (subset_closure (show r * r ∈ Function.support g from hn)))
    have hl := mono (abs_le.mp hr).1
    have hu := mono (abs_le.mp hr).2
    apply le_antisymm
    · simpa [F, gz] using hl
    · simpa [F, gz] using hu
  have hd := (dF 0).deriv
  have hf : f 0 = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
  rw [eq, zero_mul, hf] at hd
  norm_num at hd
