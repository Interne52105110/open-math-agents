import OMAStatements.S_mo_268889
import Mathlib

/-!
(1) Lebesgue measure has no atoms. (2) A nonempty open interval has cardinality continuum,
so it cannot fit in `Y`; an interior point would give such an interval (a ball).
-/

theorem OMA.solution : type_of% @OMA.S_mo_268889.main := by
  refine ⟨fun S hS => hS.measure_zero _, fun Y hY => ?_⟩
  have hI : ∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ Y := by
    intro a b hab hsub
    have h1 := Cardinal.mk_le_mk_of_subset hsub
    rw [Cardinal.mk_Ioo_real hab] at h1
    exact absurd hY (not_lt.mpr h1)
  refine ⟨hI, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  rw [Real.ball_eq_Ioo] at hball
  exact hI (x - ε) (x + ε) (by linarith) hball
