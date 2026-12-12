import OMAStatements.S_mo_307078
import Mathlib

/-!
Reflection reverses the leading coefficient in odd degree, giving opposite signs for the intermediate value theorem. The minimum of the finite root set is the unique least root.
-/

open Polynomial Filter in
theorem OMA.solution : type_of% @OMA.S_mo_307078.main := by
  constructor
  · intro P ho
    have hd : 0 < P.degree := natDegree_pos_iff_degree_pos.mp ho.pos
    have hd' : 0 < (P.comp (-X)).degree := by
      rw [← natDegree_pos_iff_degree_pos, natDegree_comp]
      simpa using ho.pos
    have hl : (P.comp (-X)).leadingCoeff = -P.leadingCoeff := by
      rw [comp_neg_X_leadingCoeff_eq, ho.neg_one_pow, neg_one_mul]
    rcases le_total 0 P.leadingCoeff with h | h
    · obtain ⟨a, ha⟩ := ((P.tendsto_atTop_of_leadingCoeff_nonneg hd h).eventually_gt_atTop 0).exists
      obtain ⟨b, hb⟩ := (((P.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos hd'
        (by rw [hl]; exact neg_nonpos.mpr h)).eventually_lt_atBot 0).exists
      have hb' : P.eval (-b) < 0 := by simpa using hb
      exact intermediate_value_univ (-b) a P.continuous ⟨hb'.le, ha.le⟩
    · obtain ⟨a, ha⟩ := ((P.tendsto_atBot_of_leadingCoeff_nonpos hd h).eventually_lt_atBot 0).exists
      obtain ⟨b, hb⟩ := (((P.comp (-X)).tendsto_atTop_of_leadingCoeff_nonneg hd'
        (by rw [hl]; exact neg_nonneg.mpr h)).eventually_gt_atTop 0).exists
      have hb' : 0 < P.eval (-b) := by simpa using hb
      exact intermediate_value_univ a (-b) P.continuous ⟨ha.le, hb'.le⟩
  · rintro R _ _ _ P hp ⟨x, hx⟩
    have mem (y : R) : y ∈ P.roots.toFinset ↔ P.eval y = 0 :=
      Multiset.mem_toFinset.trans (mem_roots hp)
    have hn : P.roots.toFinset.Nonempty := ⟨x, (mem x).mpr hx⟩
    have hm := (mem _).mp (Finset.min'_mem _ hn)
    have low (y : R) (hy : P.eval y = 0) : P.roots.toFinset.min' hn ≤ y :=
      Finset.min'_le _ y ((mem y).mpr hy)
    exact ⟨_, ⟨hm, low⟩, fun y hy => le_antisymm (hy.2 _ hm) (low y hy.1)⟩
