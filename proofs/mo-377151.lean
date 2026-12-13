import OMAStatements.S_mo_377151
import Mathlib

/-!
Keep the ample summand and adjust the effective part. Expand the quadratic form and drop the two orthogonal terms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_377151.main := by
  constructor
  · intro V _ _ E N A hadd hA Big
    constructor
    · rintro _ ⟨a,ha,e,he,rfl⟩ b hb
      exact ⟨a,ha,e+b,hadd e he b hb,add_assoc _ _ _⟩
    · rintro _ ⟨a,ha,e,he,rfl⟩ p hp
      exact ⟨a,ha,p-a,hp a (hA ha) (by simpa using he),by abel⟩
  · intro V _ _ I hs r C a p ho hn D
    let s := ∑ i, a i • C i
    have h : I p s = 0 := by simp [s, map_sum, ho]
    have he : I D D = I p p + I s s := by
      change I (p + s) (p + s) = _
      rw [map_add I, LinearMap.add_apply, map_add, map_add, h, hs s p, h, add_zero, zero_add]
    have hq : I s s = ∑ i, ∑ j, a i * a j * I (C i) (C j) := by
      unfold s
      rw [map_sum I, LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp [map_sum, mul_assoc, mul_left_comm]
    rw [he, hq]
    have lt : a ≠ 0 → I p p + (∑ i, ∑ j, a i * a j * I (C i) (C j)) < I p p :=
      fun ha => add_lt_of_neg_right _ (hn a ha)
    refine ⟨?_, lt⟩
    by_cases ha : a = 0
    · simp [ha]
    · exact (lt ha).le
