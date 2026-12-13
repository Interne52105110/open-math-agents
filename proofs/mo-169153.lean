import OMAStatements.S_mo_169153
import Mathlib

/-!
Sum the local bounds after expanding both partitions of unity.
Extend along the dense inclusion using this bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_169153.main := by
  intro E _ _ _ D k P Q A C hd hp hq hc
  have he (u : D) : A u = ∑ i, ∑ j, Q i (A (P j u)) := by
    simp only [← map_sum, hp, hq]
  let B := ∑ i, ∑ j, C i j
  have hb (u : D) : ‖A u‖ ≤ B * ‖D.subtype u‖ := by
    rw [he]
    unfold B
    simp only [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hc i j u)
  have hr : DenseRange D.subtype := by
    change Dense (Set.range ((↑) : D → E))
    rw [Subtype.range_coe]
    exact hd
  refine ⟨he, hb, A.extendOfNorm D.subtype, ⟨?_, ?_⟩, ?_⟩
  · exact LinearMap.extendOfNorm_eq hr ⟨B, hb⟩
  · exact LinearMap.norm_extendOfNorm_apply_le hr B hb
  · intro g hg
    exact (LinearMap.extendOfNorm_unique hr B hb g (LinearMap.ext hg.1)).symm
