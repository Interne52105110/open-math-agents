import OMAStatements.S_mo_481624
import Mathlib

/-!
Apply the Cauchy estimate on the ball. Locally uniform convergence is
preserved by differentiation, so iterate it and restrict to the compact set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_481624.main := by
  constructor
  · intro c R M f n hR hf hM
    apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR _ hM
    exact ⟨hf.mono Metric.ball_subset_closedBall,
      hf.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  · intro U f g hu hf _ h n K hK hKU
    have hd (m k : ℕ) : DifferentiableOn ℂ (iteratedDeriv m (f k)) U := by
      induction m with
      | zero => simpa using hf k
      | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv hu
    have ht : TendstoLocallyUniformlyOn (fun k => iteratedDeriv n (f k))
        (iteratedDeriv n g) Filter.atTop U := by
      induction n with
      | zero =>
        simp only [iteratedDeriv_zero]
        exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hu).mpr
          fun L hLU hL => h L hL hLU
      | succ n ih =>
        simp only [iteratedDeriv_succ]
        exact ih.deriv (Filter.Eventually.of_forall (hd n)) hu
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hu).mp ht K hKU hK
