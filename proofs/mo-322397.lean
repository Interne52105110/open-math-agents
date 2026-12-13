import OMAStatements.S_mo_322397
import Mathlib

/-!
Any distinguishing coordinate bounds the distance from below. At the
first disagreement one of the two legs via a third point must disagree.
-/

open OMA.S_mo_322397 in
theorem OMA.solution : type_of% @OMA.S_mo_322397.main := by
  classical
  intro E A f hs
  have pos (j k : E) (h : j ≠ k) : 0 < sepDist f hs j k := by
    rw [sepDist, dif_neg h]
    positivity
  have nn (j k : E) : 0 ≤ sepDist f hs j k := by
    by_cases h : j = k
    · simp [sepDist, h]
    · exact (pos j k h).le
  have bound (j k : E) (n : ℕ) (h : f n j ≠ f n k) :
      1 / ((n : ℝ) + 1) ≤ sepDist f hs j k := by
    have ne : j ≠ k := fun he => h (congrArg (f n) he)
    rw [sepDist, dif_neg ne]
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (Nat.cast_le.mpr (Nat.find_min' (hs j k ne) h)) _
  have sym (j k : E) : sepDist f hs j k ≤ sepDist f hs k j := by
    by_cases h : j = k
    · subst k; exact le_rfl
    rw [sepDist, dif_neg h]
    exact bound k j _ (Ne.symm (Nat.find_spec (hs j k h)))
  refine ⟨nn, ?_, fun j k => le_antisymm (sym j k) (sym k j), ?_⟩
  · intro j k
    exact ⟨fun hz => Classical.byContradiction fun h => (pos j k h).ne' hz, by rintro rfl; simp [sepDist]⟩
  · intro j k l
    by_cases h : j = l
    · subst l
      rw [sepDist, dif_pos rfl]
      exact le_max_of_le_left (nn j k)
    rw [sepDist, dif_neg h]
    have e := Nat.find_spec (hs j l h)
    by_cases he : f (Nat.find (hs j l h)) j = f (Nat.find (hs j l h)) k
    · exact le_max_of_le_right (bound k l _ (fun eq => e (he.trans eq)))
    · exact le_max_of_le_left (bound j k _ he)
