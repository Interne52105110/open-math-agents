import OMAStatements.S_mo_140448
import Mathlib

/-!
Filter all permutation pairs by the passport. Compute the cycle types
from disjoint cycles and exchange the upper and lower arms for reflection.
-/

open OMA.S_mo_140448 Equiv.Perm in
theorem OMA.solution : type_of% @OMA.S_mo_140448.main := by
  constructor
  · classical
    exact ⟨fun _ b w => Finset.univ.filter (HasPassport b w), by simp⟩
  constructor
  · have cyc {l : List (Fin 8)} (h : l.Nodup) (hn : 2 ≤ l.length) :
        l.formPerm.cycleType = {l.length} := by
      rw [(List.isCycle_formPerm h hn).cycleType, List.support_formPerm_of_nodup l h,
        List.toFinset_card_of_nodup h]
      intro x hx
      rw [hx] at hn
      contradiction
    have hb : firstTree.1.cycleType = ({3, 3} : Multiset ℕ) := by
      change (List.formPerm [2,0,1] * List.formPerm [4,3,6] : Equiv.Perm (Fin 8)).cycleType = _
      rw [Disjoint.cycleType_mul (by rw [disjoint_iff_eq_or_eq]; decide),
        cyc (by decide) (by decide),
        cyc (by decide) (by decide)]
      rfl
    have hw : firstTree.2.cycleType = ({2, 2, 2} : Multiset ℕ) := by
      unfold firstTree
      dsimp only
      rw [Disjoint.cycleType_mul (by rw [disjoint_iff_eq_or_eq]; decide),
        cycleType_swap_mul_swap_of_nodup (by decide), ← List.formPerm_pair,
        cyc (by decide) (by decide)]
      rfl
    have hf : firstTree.1 * firstTree.2 = List.formPerm [0,1,2,6,7,4,5,3] := by
      apply Equiv.ext
      decide +kernel
    refine ⟨?_, ?_, ?_, by decide⟩
    · rw [parts_partition, ← sum_cycleType, hb, Fintype.card_fin]
      rfl
    · rw [parts_partition, ← sum_cycleType, hw, Fintype.card_fin]
      rfl
    · rw [hf, parts_partition, ← sum_cycleType,
        cyc (by decide) (by decide), Fintype.card_fin]
      rfl
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 4 6 * Equiv.swap 5 7, ?_, ?_⟩
    · apply Equiv.ext
      decide +kernel
    · apply Equiv.ext
      decide +kernel
