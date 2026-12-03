import OMAStatements.S_mo_218180
import Mathlib

/-!
Convexity: the objective is the distance to a fixed vertex. Values: two distinct vertices differ by 2
in some coordinate and by at most 2 in all. Lower bound: a hidden vertex outside the miss list of the
tree is sent to the final answer of the miss branch, so all vertices but one appear in the miss list.
-/

open OMA.S_mo_218180 in
theorem OMA.solution : type_of% @OMA.S_mo_218180.main := by
  intro n
  refine ⟨fun v => ⟨?_, fun w => ?_⟩, ?_⟩
  · have e : objective v = fun z => dist z (vertex v) :=
      funext fun z => (dist_eq_norm z (vertex v)).symm
    rw [e]
    exact convexOn_dist _ convex_univ
  · show ‖vertex w - vertex v‖ = _
    split_ifs with h
    · subst h
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j => ?_
        simp only [Pi.sub_apply, vertex, Real.norm_eq_abs]
        cases w j <;> cases v j <;> norm_num
      · refine le_trans ?_ (norm_le_pi_norm (vertex w - vertex v) i)
        simp only [Pi.sub_apply, vertex, Real.norm_eq_abs]
        revert hi
        cases w i <;> cases v i <;> norm_num
  · have key : ∀ (t : QueryTree (Fin n → Bool)) (h : Fin n → Bool),
        h ∉ t.misses.1 → t.run h = t.misses.2 := by
      intro t
      induction t with
      | answer v => intro h _; rfl
      | query v hit miss _ ih =>
        intro h hh
        have hne : ¬ v = h := fun e => hh (by show h ∈ v :: miss.misses.1; simp [e])
        have hm : h ∉ miss.misses.1 :=
          fun hm => hh (by show h ∈ v :: miss.misses.1; exact List.mem_cons_of_mem _ hm)
        rw [QueryTree.run, if_neg hne]
        exact ih h hm
    intro t ht
    have hsub : Finset.univ.erase t.misses.2 ⊆ t.misses.1.toFinset := by
      intro x hx
      rw [List.mem_toFinset]
      by_contra hc
      exact (Finset.mem_erase.mp hx).1 ((ht x).symm.trans (key t x hc))
    calc 2 ^ n - 1 = (Finset.univ.erase t.misses.2).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
          simp
      _ ≤ t.misses.1.toFinset.card := Finset.card_le_card hsub
      _ ≤ _ := List.toFinset_card_le _
