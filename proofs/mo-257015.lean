import OMAStatements.S_mo_257015
import Mathlib

/-!
The search returns true exactly when some Boolean table `m` is `Good`. A good table gives the
graph `graph m`, whose conditions are literally the fields of `IsSRGWith`. Conversely a strongly
regular graph `G` gives the table `m i j = decide (G.Adj i j)`, and `graph m = G` because the
adjacency of `G` is symmetric and irreflexive; the strongly regular structure transfers along this
equality since decidability instances form a subsingleton.
-/

theorem OMA.solution : type_of% @OMA.S_mo_257015.main := by
  have key : ∀ (G H : SimpleGraph (Fin 3250)) (_ : G = H) (i1 : DecidableRel G.Adj)
      (i2 : DecidableRel H.Adj), G.IsSRGWith 3250 57 0 1 → H.IsSRGWith 3250 57 0 1 := by
    intro G H e i1 i2 h
    subst e
    obtain rfl := Subsingleton.elim i1 i2
    exact h
  have hS : OMA.S_mo_257015.search 3250 57 = true ↔
      ∃ m : OMA.S_mo_257015.Mask 3250, OMA.S_mo_257015.Good 57 m := by
    unfold OMA.S_mo_257015.search
    exact decide_eq_true_iff
  rw [hS]
  constructor
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨OMA.S_mo_257015.graph m, inferInstance, ?_⟩
    exact
      { card := by simp
        regular := fun v => h1 v
        of_adj := h2
        of_not_adj := fun v w hvw hn => h3 v w hvw hn }
  · rintro ⟨G, inst, h⟩
    let m : OMA.S_mo_257015.Mask 3250 := fun i j => decide (G.Adj i j)
    have hGm : OMA.S_mo_257015.graph m = G := by
      ext a b
      simp only [OMA.S_mo_257015.graph, SimpleGraph.fromRel_adj, m, decide_eq_true_eq]
      constructor
      · rintro ⟨-, hab | hba⟩
        · exact hab
        · exact hba.symm
      · intro hab
        exact ⟨hab.ne, Or.inl hab⟩
    have h' := key G _ hGm.symm inst inferInstance h
    exact ⟨m, fun v => h'.regular v, h'.of_adj, fun i j hij hn => h'.of_not_adj hij hn⟩
