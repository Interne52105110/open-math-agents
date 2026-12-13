import OMAStatements.S_mo_65724
import Mathlib

/-!
At index two a product lies in the subgroup exactly when its factors
have matching membership. This gives multiplicativity of the sign.
-/

theorem OMA.solution : type_of% @OMA.S_mo_65724.main := by
  classical
  intro G _ H h
  refine ⟨Subgroup.normal_of_index_eq_two h, ⟨{
    toFun := fun g => if g ∈ H then 1 else -1
    map_one' := by simp
    map_mul' := by
      intro a b
      by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;>
        simp [Subgroup.mul_mem_iff_of_index_two h, ha, hb]
  }, ?_⟩⟩
  intro g
  exact ⟨fun hg => if_pos hg, fun hg => if_neg hg⟩
