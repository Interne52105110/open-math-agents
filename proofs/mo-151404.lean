import OMAStatements.S_mo_151404
import Mathlib

/-!
A noncommutative simple group is perfect. The index two membership criterion puts all commutators inside T, and the order formula separates T from every member of the family.
-/

open OMA.S_mo_151404 in
theorem OMA.solution : type_of% @OMA.S_mo_151404.main := by
  intro R _ T h ht hs hn hr
  have perfect (G : Type) [Group G] [IsSimpleGroup G] (ng : ¬ IsMulCommutative G) :
      commutator G = ⊤ := by
    have hc : (commutator G).Normal := inferInstance
    exact hc.eq_bot_or_eq_top.resolve_left (fun e => ng ((commutator_eq_bot_iff G).mp e))
  refine ⟨le_antisymm ?_ ?_, fun n => ?_, fun n => ⟨fun e => ?_⟩⟩
  · apply Subgroup.commutator_le.mpr
    intro x _ y _
    simp only [commutatorElement_def, Subgroup.mul_mem_iff_of_index_two ht,
      Subgroup.inv_mem_iff]
    tauto
  · have hp : Group.IsPerfect T := Group.isPerfect_def.mpr (perfect T hn)
    exact (Subgroup.isPerfect_iff.mp hp).ge.trans (Subgroup.commutator_mono le_top le_top)
  · have := (hr n).1
    exact perfect _ (hr n).2
  have hc := T.card_mul_index
  rw [ht, h 0] at hc
  have he := Nat.card_congr e.toEquiv
  rw [h n] at he
  have hm : reeOrder 0 ≤ reeOrder n := by
    unfold reeOrder
    dsimp only
    have hq : 2 ^ (2 * 0 + 1) ≤ (2 : ℕ) ^ (2*n+1) := by gcongr <;> omega
    gcongr
  norm_num [reeOrder] at hc
  have h0 : reeOrder 0 = 35942400 := by norm_num [reeOrder]
  omega
