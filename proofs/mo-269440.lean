import OMAStatements.S_mo_269440
import Mathlib

/-!
The control equal to 1 at t = 1/2 and to 0 elsewhere is measurable with values in {0, 1}. It vanishes
almost everywhere, so its integral is 0, which is at most the integral of any nonnegative admissible
control. Where it is 0 the Hamiltonian -κ v is maximized (κ > 0), i.e. almost everywhere, but at
t = 1/2 the value v = 0 does strictly better than v = 1.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_269440.main := by
  have hnull : ∀ᵐ t : ℝ ∂volume, t ≠ 1/2 := by
    filter_upwards [(Set.countable_singleton (1/2 : ℝ)).ae_notMem volume] with t ht
    exact ht
  refine ⟨fun t => if t = 1/2 then 1 else 0,
    ⟨Measurable.ite (measurableSet_singleton (1/2 : ℝ)) measurable_const measurable_const,
      fun t => ?_⟩, ?_, ?_, ?_⟩
  · show (if t = 1/2 then (1 : ℝ) else 0) = 0 ∨ (if t = 1/2 then (1 : ℝ) else 0) = 1
    split_ifs <;> simp
  · intro v hv
    have h0 : ∫ t in (0 : ℝ)..1, (if t = 1/2 then (1 : ℝ) else 0) = 0 :=
      intervalIntegral.integral_zero_ae (hnull.mono fun t ht _ => if_neg ht)
    refine h0.le.trans (intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_)
    rcases hv.2 t with h | h
    · rw [h]
    · rw [h]; norm_num
  · intro κ hκ
    refine ae_restrict_of_ae (hnull.mono fun t ht v hv => ?_)
    show -κ * v ≤ -κ * (if t = 1/2 then 1 else 0)
    rw [if_neg ht]
    rcases hv with h | h
    · rw [h]
    · rw [h]; linarith
  · intro κ hκ
    refine ⟨1/2, ⟨by norm_num, by norm_num⟩, fun h => ?_⟩
    have h1 : -κ * 0 ≤ -κ * (if (1/2 : ℝ) = 1/2 then 1 else 0) := h 0 (Or.inl rfl)
    rw [if_pos rfl] at h1
    linarith
