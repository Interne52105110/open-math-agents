import OMAStatements.S_mo_429072
import Mathlib

/-!
In finite dimension the dual is finite-dimensional, hence proper, so the bounded sequence `u` has a
convergent (hence Cauchy) subsequence, which contradicts the uniform separation `r ≤ dist (u m) (u n)`.
So the hypotheses are never met and any `δ` works.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429072.main := by
  intro E _ _ _ ε hε
  refine ⟨1, one_pos, ?_⟩
  intro u f hu _ ⟨r, hr, hsep⟩
  exfalso
  have hP : ProperSpace (E →L[ℝ] ℝ) := FiniteDimensional.proper_real _
  have hmem : ∀ n, u n ∈ Metric.closedBall (0 : E →L[ℝ] ℝ) 1 := fun n =>
    mem_closedBall_zero_iff.mpr (hu n)
  obtain ⟨a, _, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq r (by linarith)
  have h1 := hN (N + 1) (Nat.le_succ N)
  have h2 := hsep (φ (N + 1)) (φ N) (hφ (Nat.lt_succ_self N)).ne'
  simp only [Function.comp_apply] at h1
  linarith
