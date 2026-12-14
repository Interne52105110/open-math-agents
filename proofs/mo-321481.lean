import OMAStatements.S_mo_321481
import Mathlib

/-!
Regularize intersections by closing their interiors. For distributivity,
restrict the interior of the left side to the open complement of the
common summand, where it lies in the other two sets.
-/

open OMA.S_mo_321481 in
theorem OMA.solution : type_of% @OMA.S_mo_321481.main := by
  intro X t
  have closed (a : RegClosed X) : IsClosed a.1 := by
    rw [← a.2]
    exact isClosed_closure
  have reg (s : Set X) (h : IsOpen s) : closure (interior (closure s)) = closure s :=
    isClosed_closure.closure_interior_subset.antisymm (closure_mono h.subset_interior_closure)
  have unionReg (a b : RegClosed X) :
      closure (interior (a.1 ∪ b.1)) = a.1 ∪ b.1 := by
    refine ((closed a).union (closed b)).closure_interior_subset.antisymm (Set.union_subset ?_ ?_)
    · exact a.2.ge.trans (closure_mono (interior_mono Set.subset_union_left))
    · exact b.2.ge.trans (closure_mono (interior_mono Set.subset_union_right))
  let alg : BooleanAlgebra (RegClosed X) := {
    le := fun a b => a.1 ⊆ b.1
    le_refl := fun _ => Set.Subset.rfl
    le_trans := fun _ _ _ h k => Set.Subset.trans h k
    le_antisymm := fun _ _ h k => Subtype.ext (Set.Subset.antisymm h k)
    sup := fun a b => ⟨_, unionReg a b⟩
    le_sup_left := fun _ _ => Set.subset_union_left
    le_sup_right := fun _ _ => Set.subset_union_right
    sup_le := fun _ _ _ h k => Set.union_subset h k
    inf := fun a b => ⟨closure (interior (a.1 ∩ b.1)), closure_interior_idem⟩
    inf_le_left := fun a _ => closure_minimal (interior_subset.trans Set.inter_subset_left) (closed a)
    inf_le_right := fun _ b => closure_minimal (interior_subset.trans Set.inter_subset_right) (closed b)
    le_inf := fun a _ _ h k => a.2.ge.trans (closure_mono (interior_mono (Set.subset_inter h k)))
    le_sup_inf := by
      intro a b c
      change closure (interior ((a.1 ∪ b.1) ∩ (a.1 ∪ c.1))) ⊆
        a.1 ∪ closure (interior (b.1 ∩ c.1))
      refine closure_minimal ?_ ((closed a).union isClosed_closure)
      intro x hx
      by_cases h : x ∈ a.1
      · exact Or.inl h
      right
      apply subset_closure
      refine interior_maximal (t := (a.1)ᶜ ∩ interior ((a.1 ∪ b.1) ∩ (a.1 ∪ c.1)))
        ?_ ((closed a).isOpen_compl.inter isOpen_interior) ⟨h, hx⟩
      intro y hy
      have hy' := interior_subset hy.2
      exact ⟨Or.resolve_left hy'.1 hy.1, Or.resolve_left hy'.2 hy.1⟩
    bot := ⟨∅, by simp⟩
    top := ⟨Set.univ, by simp⟩
    compl := fun a => ⟨_, reg _ (closed a).isOpen_compl⟩
    inf_compl_le_bot := by
      intro a
      change closure (interior (a.1 ∩ closure a.1ᶜ)) ⊆ ∅
      refine closure_minimal ?_ isClosed_empty
      rw [closure_compl, interior_inter]
      exact fun _ h => (interior_subset h.2) h.1
    top_le_sup_compl := by
      intro a x _
      change x ∈ a.1 ∨ x ∈ closure a.1ᶜ
      exact or_iff_not_imp_left.mpr fun h => subset_closure h
    le_top := fun _ => Set.subset_univ _
    bot_le := fun _ => Set.empty_subset _
  }
  exact ⟨alg, fun _ _ => Iff.rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
