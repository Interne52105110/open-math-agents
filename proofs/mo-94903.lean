import OMAStatements.S_mo_94903
import Mathlib

/-!
Directedness bounds every finite supremum by a single seminorm. For the inductive topology, use the topology induced by the functional itself as a candidate.
-/

open OMA.S_mo_94903 in
theorem OMA.solution : type_of% @OMA.S_mo_94903.main := by
  classical
  constructor
  · intro E ι _ _ _ _ p hp hd f
    constructor
    · intro hf
      obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous hp
        ((normSeminorm ℝ ℝ).comp f) hf.norm
      have aux (t : Finset ι) : ∃ i, t.sup p ≤ p i := by
        induction t using Finset.induction_on with
        | empty => exact ⟨Classical.arbitrary ι, by simp⟩
        | @insert a t _ ih =>
          obtain ⟨i, hi⟩ := ih
          obtain ⟨j, hj, hj'⟩ := hd a i
          exact ⟨j, by rw [Finset.sup_insert]; exact sup_le hj (hi.trans hj')⟩
      obtain ⟨i, hi⟩ := aux s
      refine ⟨i, C, C.property, fun x => ?_⟩
      rw [← Real.norm_eq_abs]
      exact (hC x).trans (mul_le_mul_of_nonneg_left (hi x) C.property)
    · rintro ⟨i, c, hc, h⟩
      apply WithSeminorms.continuous_real_rng hp f
      refine ⟨{i}, ⟨c, hc⟩, fun x => ?_⟩
      rw [Finset.sup_singleton]
      exact (le_abs_self _).trans (h x)
  · intro I E F _ _ _ ι f
    unfold lcInductiveTopology
    constructor
    · intro hf i
      let _ : TopologicalSpace E := lcInductiveTopology ι
      apply hf.comp
      rw [continuous_sInf_rng]
      intro t ht
      exact ht.2.2.2 i
    · intro h
      rw [continuous_iff_le_induced]
      apply sInf_le
      let _ : TopologicalSpace E := TopologicalSpace.induced f inferInstance
      have hp := f.withSeminorms_induced (norm_withSeminorms ℝ ℝ)
      refine ⟨hp.toLocallyConvexSpace, hp.topologicalAddGroup, hp.continuousSMul, ?_⟩
      intro i
      exact continuous_induced_rng.mpr (h i)