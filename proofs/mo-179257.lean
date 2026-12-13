import OMAStatements.S_mo_179257
import Mathlib

/-!
Multiplication by a bounded function preserves convergence to zero by squeezing.
For closedness, approximate uniformly within half the requested tolerance.
-/

open Filter OMA.S_mo_179257 in
theorem OMA.solution : type_of% @OMA.S_mo_179257.main := by
  intro A _ U
  let L : Filter ℕ := U
  let I := nullSeqIdeal A U
  have ht (f : BoundedContinuousFunction ℕ A) (hf : f ∈ I) :
      Tendsto f L (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hf
  have mem (f : BoundedContinuousFunction ℕ A) (hf : Tendsto f L (nhds 0)) :
      f ∈ I := tendsto_zero_iff_norm_tendsto_zero.mp hf
  refine ⟨mem 0 tendsto_const_nhds, ?_, ?_, ?_, ?_⟩
  · intro f hf g hg
    apply mem
    have h := (ht f hf).add (ht g hg)
    rw [add_zero] at h
    exact h
  · intro f hf
    apply mem
    have h := (ht f hf).neg
    rw [neg_zero] at h
    exact h
  · intro g f hf
    have h : Tendsto (fun n => ‖g‖ * ‖f n‖) L (nhds 0) := by
      have hh := (tendsto_zero_iff_norm_tendsto_zero.mp (ht f hf)).const_mul ‖g‖
      rw [mul_zero] at hh
      exact hh
    constructor
    · exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
        (norm_mul_le (g n) (f n)).trans
          (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm n) (norm_nonneg _))) h
    · exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
        (norm_mul_le (f n) (g n)).trans (by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm n) (norm_nonneg _))) h
  · apply isClosed_of_closure_subset
    intro f hf
    apply mem
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp (ht g hg) (ε / 2) (half_pos hε)] with n hn
    have hfg : dist (f n) (g n) ≤ dist f g := BoundedContinuousFunction.dist_coe_le_dist n
    exact (dist_triangle _ (g n) _).trans_lt (by linarith)
