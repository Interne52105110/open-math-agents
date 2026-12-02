import OMAStatements.S_arxiv_2207_02319
import Mathlib

/-!
The graph map `g t = (t, ψ t)` is measurable, and the complement of the closure of its range
pulls back to the empty set, so it is null for the image measure; the closed set
`closure (range g)` is therefore of full measure and contains the support. The second
inclusion holds as `{p | η₁ p.1 = η₂ p.2}` is closed and contains the range.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_02319.main := by
  intro Y _ _ ν η₁ η₂ ψ h1 h2 hψ h
  refine ⟨?_, ?_⟩
  · have hg : Measurable (fun t : Set.Icc (0 : ℝ) 1 => (t, ψ t)) := measurable_id.prodMk hψ
    apply Measure.support_subset_of_isClosed isClosed_closure
    rw [mem_ae_iff, Measure.map_apply hg isClosed_closure.isOpen_compl.measurableSet]
    have he : (fun t : Set.Icc (0 : ℝ) 1 => (t, ψ t)) ⁻¹'
        (closure (range fun t : Set.Icc (0 : ℝ) 1 => (t, ψ t)))ᶜ = ∅ := by
      ext t
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact subset_closure (mem_range_self t)
    rw [he, measure_empty]
  · exact closure_minimal (range_subset_iff.2 h)
      (isClosed_eq (h1.comp continuous_fst) (h2.comp continuous_snd))
