import OMAStatements.S_mo_419542
import Mathlib

/-!
Disproof. In the down-set lattice every principal down-set `D X` is completely join-prime:
if `D X` is below a binary join (union) then it is below one of the two pieces. In `Opens ℝ`
no nonempty open set `U` has this property, since `U = (U \ {u}) ∪ (U \ {v})` for two distinct
points `u, v ∈ U`. If `C` is empty the down-set lattice is a singleton, impossible too.
-/

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419542.main) := by
  rintro ⟨C, _, ⟨e⟩⟩
  have hne : e ⊥ ≠ e ⊤ := e.injective.ne bot_ne_top
  obtain ⟨X⟩ : Nonempty C := by
    by_contra hC
    rw [not_nonempty_iff] at hC
    exact hne (@Subsingleton.elim _ ⟨fun S T => by
      cases S
      cases T
      congr
      exact Set.ext fun Y => (hC.false Y).elim⟩ _ _)
  let D : OMA.S_mo_419542.PresheafSubterminal C :=
    ⟨{Y | Nonempty (Y ⟶ X)}, fun f hY => Nonempty.map (fun g => f ≫ g) hY⟩
  let E : OMA.S_mo_419542.PresheafSubterminal C := ⟨∅, fun _ h => h⟩
  have hXD : X ∈ D.carrier := ⟨𝟙 X⟩
  have hD : ∀ S : OMA.S_mo_419542.PresheafSubterminal C, X ∈ S.carrier → D ≤ S :=
    fun S hS => show D.carrier ⊆ S.carrier from
      fun Y hY => Nonempty.elim hY fun g => S.downward_closed g hS
  have hU : ((e.symm D : TopologicalSpace.Opens ℝ) : Set ℝ).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    have h1 : e.symm D ≤ e.symm E := SetLike.coe_subset_coe.mp (by rw [h]; exact Set.empty_subset _)
    have h2 : D ≤ E := e.symm.le_iff_le.mp h1
    exact (show D.carrier ⊆ E.carrier from h2) hXD
  obtain ⟨u, hu⟩ := hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (e.symm D).isOpen u hu
  have hv : u + ε / 2 ∈ ((e.symm D : TopologicalSpace.Opens ℝ) : Set ℝ) := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show u + ε / 2 - u = ε / 2 by ring,
      abs_of_pos (by linarith)]
    linarith)
  let V1 : TopologicalSpace.Opens ℝ :=
    ⟨((e.symm D : TopologicalSpace.Opens ℝ) : Set ℝ) \ {u}, (e.symm D).isOpen.sdiff isClosed_singleton⟩
  let V2 : TopologicalSpace.Opens ℝ :=
    ⟨((e.symm D : TopologicalSpace.Opens ℝ) : Set ℝ) \ {u + ε / 2},
      (e.symm D).isOpen.sdiff isClosed_singleton⟩
  let W : OMA.S_mo_419542.PresheafSubterminal C :=
    ⟨(e V1).carrier ∪ (e V2).carrier, fun f h => h.elim
      (fun h => Or.inl ((e V1).downward_closed f h)) (fun h => Or.inr ((e V2).downward_closed f h))⟩
  have h1 : V1 ≤ e.symm W :=
    e.le_symm_apply.mpr (show (e V1).carrier ⊆ W.carrier from Set.subset_union_left)
  have h2 : V2 ≤ e.symm W :=
    e.le_symm_apply.mpr (show (e V2).carrier ⊆ W.carrier from Set.subset_union_right)
  have h3 : e.symm D ≤ e.symm W := by
    refine SetLike.coe_subset_coe.mp fun x hx => ?_
    by_cases hxu : x = u
    · refine (SetLike.coe_subset_coe.mpr h2) (Set.mem_sdiff_of_mem hx fun h => ?_)
      rw [Set.mem_singleton_iff, hxu] at h
      linarith
    · exact (SetLike.coe_subset_coe.mpr h1) (Set.mem_sdiff_of_mem hx hxu)
  have h4 : D ≤ W := e.symm.le_iff_le.mp h3
  have hXW : X ∈ W.carrier := (show D.carrier ⊆ W.carrier from h4) hXD
  rcases hXW with h | h
  · have h5 : e.symm D ≤ V1 := e.symm_apply_le.mpr (hD _ h)
    exact (Set.notMem_of_mem_sdiff ((SetLike.coe_subset_coe.mpr h5) hu)) (Set.mem_singleton u)
  · have h5 : e.symm D ≤ V2 := e.symm_apply_le.mpr (hD _ h)
    exact (Set.notMem_of_mem_sdiff ((SetLike.coe_subset_coe.mpr h5) hv))
      (Set.mem_singleton (u + ε / 2))
