import OMAStatements.S_arxiv_2305_15246
import Mathlib

/-!
Every admissible interval contains y, so each infimum is at most f y. Conversely, for c < f y pick a
real c' strictly between; lower semicontinuity gives an open interval around y on which f > c', so
the infimum over that interval is at least c', hence at least c.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_15246.main := by
  intro f hf y
  apply le_antisymm
  · refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    obtain ⟨c', hcc', hc'⟩ := EReal.lt_iff_exists_real_btwn.mp hc
    have hc'r : c' < f y := EReal.coe_lt_coe_iff.mp hc'
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff_ball.mp (lowerSemicontinuousAt_iff.mp (hf y) c' hc'r)
    let I : {I : Set ℝ // I.OrdConnected ∧ y ∈ I} :=
      ⟨Set.Ioo (y - δ) (y + δ), Set.ordConnected_Ioo, ⟨by linarith, by linarith⟩⟩
    refine le_trans hcc'.le (le_iSup_of_le I (le_iInf fun x => ?_))
    have hx : (x : ℝ) ∈ Metric.ball y δ := by
      rw [Real.ball_eq_Ioo]
      exact x.2
    exact EReal.coe_le_coe_iff.mpr (hball x hx).le
  · exact iSup_le fun I => iInf_le_of_le ⟨y, I.2.2⟩ le_rfl
