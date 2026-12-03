import OMAStatements.S_mo_381633
import Mathlib

/-!
(a) Under joint independence, `m i` is independent of the join over any set of indices not
containing `i` (`indep_iSup_of_disjoint`). (b) The empty graph has degree zero, so (a) gives one
direction; conversely a graph of degree zero has no edges, so each `m i` is independent of the join
of all the others, and the product formula for `iIndep` follows by induction on the finset.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_381633.main := by
  intro Ω ι mΩ μ _ m hle
  have A : ∀ (k : ℕ) (G : SimpleGraph ι), (∀ i, (G.neighborSet i).encard ≤ k) →
      iIndep m μ → OMA.S_mo_381633.GraphDependent m μ k G := by
    intro k G hk hind
    refine ⟨hk, fun i => ?_⟩
    have := indep_iSup_of_disjoint hle hind (S := {i}) (T := {j | j ≠ i ∧ ¬ G.Adj i j})
      (Set.disjoint_singleton_left.2 (fun h => (h : i ≠ i ∧ ¬ G.Adj i i).1 rfl))
    rwa [iSup_singleton] at this
  refine ⟨A, ⟨?_, fun hind => ⟨⊥, A 0 ⊥ (fun i => ?_) hind⟩⟩⟩
  · rintro ⟨G, hk, hind⟩
    have hno : ∀ i j, ¬ G.Adj i j := by
      intro i j hij
      have h0 := hk i
      rw [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero] at h0
      have hj : j ∈ G.neighborSet i := hij
      rw [h0] at hj
      exact hj
    classical
    rw [iIndep_iff]
    intro s f hf
    revert hf
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert i t hit ih =>
      intro hf
      rw [Finset.set_biInter_insert, Finset.prod_insert hit,
        ← ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
      have hi := hf i (Finset.mem_insert_self i t)
      have hT : MeasurableSet[⨆ j ∈ {j | j ≠ i ∧ ¬ G.Adj i j}, m j] (⋂ x ∈ t, f x) := by
        refine Finset.measurableSet_biInter t (fun j hj => ?_)
        have hjm := hf j (Finset.mem_insert_of_mem hj)
        have hle' : m j ≤ ⨆ j ∈ {j | j ≠ i ∧ ¬ G.Adj i j}, m j :=
          le_iSup₂ (f := fun j (_ : j ∈ {j | j ≠ i ∧ ¬ G.Adj i j}) => m j) j
            (show j ≠ i ∧ ¬ G.Adj i j from ⟨fun h => hit (h ▸ hj), hno i j⟩)
        exact hle' _ hjm
      exact (Indep_iff _ _ μ).1 (hind i) _ _ hi hT
  · have he : (⊥ : SimpleGraph ι).neighborSet i = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 (fun j hj => (SimpleGraph.bot_adj i j).1 hj)
    rw [he]
    simp
