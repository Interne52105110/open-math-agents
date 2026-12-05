import OMAStatements.S_mo_425001
import Mathlib

/-!
Counterexample: V = ball 0 2, U = closedBall 0 1, e = 1 and f(z, p) = sin (z * p 0).
Given a degree bound m, take p 0 = π (m+1): f(·, p) vanishes at the m+2 points j/(m+1),
so the lower estimate forces Q p to vanish there, hence Q p = 0. The upper estimate then
gives f(z, p) = 0 on U, false at z = (1/2)/(m+1) where f(z, p) = sin (π/2) = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_425001.main := by
  intro h
  have hf : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 1 → ℂ) => Complex.sin (q.1 * q.2 0))
      (Metric.ball (0 : ℂ) 2 ×ˢ Set.univ) := by
    intro x _
    have h1 : AnalyticAt ℂ (fun q : ℂ × (Fin 1 → ℂ) => q.2 0) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
        (ContinuousLinearMap.snd ℂ ℂ (Fin 1 → ℂ))).analyticAt x
    have h2 : AnalyticAt ℂ (fun q : ℂ × (Fin 1 → ℂ) => q.1 * q.2 0) x :=
      analyticAt_fst.mul h1
    exact Complex.analyticAt_sin.comp h2
  obtain ⟨m, c₁, c₂, Q, hc1, -, hdeg, hU⟩ := h (Metric.ball 0 2) (Metric.closedBall 0 1) 1
    Metric.isOpen_ball Metric.isBounded_ball
    ((convex_ball (0 : ℂ) 2).isConnected (Metric.nonempty_ball.2 (by norm_num)))
    (isCompact_closedBall 0 1) (Metric.closedBall_subset_ball (by norm_num)) one_pos _ hf
  have key : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ p : Fin 1 → ℂ,
      c₁ * ‖(Q p).eval z‖ ≤ ‖Complex.sin (z * p 0)‖ ∧
        ‖Complex.sin (z * p 0)‖ ≤ c₂ * ‖(Q p).eval z‖ := hU
  have hM : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  let p : Fin 1 → ℂ := fun _ => (Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ)
  let g : Fin (m + 2) → ℂ := fun j => ((j : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)
  have hg : Function.Injective g := by
    intro i j hij
    simp only [g] at hij
    rw [div_left_inj' hM] at hij
    exact Fin.ext (by exact_mod_cast hij)
  have hgU : ∀ j, g j ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro j
    rw [Metric.mem_closedBall, dist_zero_right]
    simp only [g]
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one (by positivity)]
    have := j.isLt
    exact_mod_cast (by omega : (j : ℕ) ≤ m + 1)
  have hf0 : ∀ j, Complex.sin (g j * p 0) = 0 := by
    intro j
    rw [show g j * p 0 = ((j : ℕ) : ℂ) * Real.pi by
      simp only [g, p]
      rw [div_mul_eq_mul_div, div_eq_iff hM]
      ring]
    exact Complex.sin_nat_mul_pi _
  have hroot : ∀ j, (Q p).eval (g j) = 0 := by
    intro j
    have h1 := (key (g j) (hgU j) p).1
    rw [hf0 j, norm_zero] at h1
    have h2 : ‖(Q p).eval (g j)‖ ≤ 0 := le_of_mul_le_mul_left (by rwa [mul_zero]) hc1
    exact norm_eq_zero.1 (le_antisymm h2 (norm_nonneg _))
  have hQ : Q p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (Q p) hg hroot
    (by rw [Fintype.card_fin]; have := hdeg p; omega)
  let z0 : ℂ := (1 / 2 : ℂ) / ((m + 1 : ℕ) : ℂ)
  have hz0 : z0 ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_natCast,
      div_le_one (by positivity)]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    push_cast
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h3 := (key z0 hz0 p).2
  rw [hQ, Polynomial.eval_zero, norm_zero, mul_zero] at h3
  rw [show z0 * p 0 = (Real.pi : ℂ) / 2 by
    simp only [z0, p]
    rw [div_mul_eq_mul_div, div_eq_iff hM]
    ring, Complex.sin_pi_div_two, norm_one] at h3
  linarith
