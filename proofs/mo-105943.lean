import OMAStatements.S_mo_105943
import Mathlib

/-!
Bound each partition sum by the sum of the two variations. Apply the product rule also to constants.
-/

theorem OMA.solution : type_of% @OMA.S_mo_105943.main := by
  intro a b f g c
  have hc : BoundedVariationOn (fun _ : ℝ => c) (Set.Icc a b) := by
    simp [BoundedVariationOn, eVariationOn]
  refine ⟨hc, fun hf hg => ⟨?_, hc.mul hf, hf.mul hg⟩⟩
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨hf.lt_top, hg.lt_top⟩)
  refine iSup_le fun ⟨n, u, hu, hs⟩ => ?_
  refine le_trans ?_ (add_le_add (eVariationOn.sum_le (n := n) hu hs)
    (eVariationOn.sum_le (n := n) hu hs))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.add_apply, edist_eq_enorm_sub]
  rw [add_sub_add_comm]
  exact enorm_add_le _ _
