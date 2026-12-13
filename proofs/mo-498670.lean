import OMAStatements.S_mo_498670
import Mathlib

/-!
Normalize by the inverse augmentation so that the difference from one is nilpotent. Apply the unit criterion to a sum equal to one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_498670.main := by
  intro k A _ _ _ eps hn
  have hu (a : A) : IsUnit a ↔ eps a ≠ 0 := by
    refine ⟨fun h => (h.map eps).ne_zero, fun ha => ?_⟩
    let u := algebraMap k A (eps a)⁻¹
    have h := (hn (1 - u * a) (by simp [u, ha])).isUnit_one_sub
    rw [sub_sub_cancel] at h
    have hi := (isUnit_iff_ne_zero.mpr ha).map (algebraMap k A)
    have h' := hi.mul h
    rwa [← mul_assoc, show algebraMap k A (eps a) * u = 1 by
      unfold u; rw [← map_mul, mul_inv_cancel₀ ha, map_one], one_mul] at h'
  have : Nontrivial A := ⟨0, 1, fun h => by
    have e := congrArg eps h
    rw [map_zero, map_one] at e
    exact zero_ne_one e⟩
  refine ⟨{ isUnit_or_isUnit_of_add_one := ?_ }, hu⟩
  intro a b h
  rw [hu, hu]
  have e := congrArg eps h
  rw [map_add, map_one] at e
  by_cases ha : eps a = 0
  · exact Or.inr (fun hb => by simp [ha, hb] at e)
  · exact Or.inl ha
