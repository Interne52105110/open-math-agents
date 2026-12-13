import OMAStatements.S_mo_476159
import Mathlib

/-!
On positive inputs each increment is the change in a step function
whose height is the absolute jump. The resulting sum telescopes.
-/

open OMA.S_mo_476159 in
theorem OMA.solution : type_of% @OMA.S_mo_476159.main := by
  intro a b ha hb
  refine ⟨⟨lt_min ha hb, ?_⟩, ?_, ?_⟩
  · intro x hx
    unfold switchDiff
    rw [if_pos hx]
    split
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · intro x hx
    exact if_neg (by linarith : ¬ 1 < x) |>.trans (if_neg (not_lt.mpr hx))
  · intro n x hx hm
    let d (i : Fin (n+1)) := if 1 < x i then |a - b| else 0
    have hp (i : Fin (n+1)) := hx.trans_le (hm.monotone (Fin.zero_le i))
    have step (i : Fin n) : |switchDiff a b (x i.succ) - switchDiff a b (x i.castSucc)| =
        d i.succ - d i.castSucc := by
      have hi := hm (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      by_cases h : 1 < x i.castSucc
      · simp [switchDiff, d, h, h.trans hi]
      · by_cases k : 1 < x i.succ <;> simp [switchDiff, d, h, k, hp]
    simp_rw [step]
    rw [Finset.sum_sub_distrib]
    have e : (∑ i : Fin n, d i.succ) - (∑ i : Fin n, d i.castSucc) =
        d (Fin.last n) - d 0 := by
      linarith [Fin.sum_univ_succ d, Fin.sum_univ_castSucc d]
    rw [e]
    constructor
    · exact sub_le_self _ (by unfold d; split <;> positivity) |>.trans
        (by unfold d; split <;> simp)
    · intro h k
      simp [d, k, not_lt.mpr h]
