import OMAStatements.S_arxiv_1801_07206
import Mathlib

/-!
(1) Completing the square, -q^2/2 + q c ≤ c^2/2, and Cauchy-Schwarz, c^2 ≤ ‖k‖^2 E.
(2) G t = E t * exp (2 α t) has derivative 2 exp (2 α t) (D t / 2 + α E t) ≤ 0 for t > 0,
so G is antitone on [0, ∞), hence E t * exp (2 α t) ≤ E 0, and multiply by exp (-2 α t).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07206.main := by
  intro L _ lam k w q D E α hcont hderiv hineq
  have hE : ∀ t, E t = ‖w t‖ ^ 2 := fun _ => rfl
  have hα : α = lam - ‖k‖ ^ 2 / 2 := rfl
  have part1 : ∀ t > 0, D t / 2 + α * E t ≤ 0 := by
    intro t ht
    have h1 := abs_real_inner_le_norm k (w t)
    have h2 : (inner ℝ k (w t)) ^ 2 ≤ ‖k‖ ^ 2 * ‖w t‖ ^ 2 := by
      rw [← mul_pow]
      exact sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    have h3 := hineq t ht
    rw [hE] at h3 ⊢
    rw [hα]
    nlinarith [sq_nonneg (q t - inner ℝ k (w t))]
  refine ⟨part1, ?_⟩
  set G : ℝ → ℝ := fun t => E t * Real.exp (2 * α * t) with hG
  have hd : ∀ t > 0, HasDerivAt G
      (D t * Real.exp (2 * α * t) + E t * (Real.exp (2 * α * t) * (2 * α))) t := by
    intro t ht
    have he : HasDerivAt (fun x : ℝ => Real.exp (2 * α * x)) (Real.exp (2 * α * t) * (2 * α)) t := by
      have := ((hasDerivAt_id t).const_mul (2 * α)).exp
      simpa using this
    exact (hderiv t ht).mul he
  have hanti : AntitoneOn G (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact hcont.mul (by fun_prop)
    · rw [interior_Ici]
      intro t ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hd t ht).deriv]
      have hp := part1 t ht
      have hpos := Real.exp_pos (2 * α * t)
      have : D t * Real.exp (2 * α * t) + E t * (Real.exp (2 * α * t) * (2 * α)) =
          2 * Real.exp (2 * α * t) * (D t / 2 + α * E t) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hp
  intro t ht
  have hGt : G t ≤ G 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [hG, mul_zero, Real.exp_zero, mul_one] at hGt
  have hexp : Real.exp (2 * α * t) * Real.exp (-2 * α * t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hpos := Real.exp_pos (-2 * α * t)
  calc E t = E t * Real.exp (2 * α * t) * Real.exp (-2 * α * t) := by
        rw [mul_assoc, hexp, mul_one]
    _ ≤ E 0 * Real.exp (-2 * α * t) := mul_le_mul_of_nonneg_right hGt hpos.le
