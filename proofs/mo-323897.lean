import OMAStatements.S_mo_323897
import Mathlib

/-!
A realizing perfect matching only joins vertices of the same wanted colour (the edge colour is
symmetric), so it splits into perfect matchings of the colour classes, using only kept edges.
Conversely a family of perfect matchings of the colour graphs glues into a realizing one.
The two maps are mutually inverse (extensionality of subgraphs).
-/

theorem OMA.solution : type_of% @OMA.S_mo_323897.main := by
  intro n k G color wanted hsym
  have O : ∀ M : G.Subgraph, OMA.S_mo_323897.Realizes color wanted M →
      ∀ u v, M.Adj u v → wanted u = wanted v := by
    intro M hM u v h
    rw [← hM.2 u v h, ← hM.2 v u h.symm]
    exact hsym u v (M.adj_sub h)
  let Φ : {M : G.Subgraph // OMA.S_mo_323897.Realizes color wanted M} → (a : Fin k) →
      {M : (OMA.S_mo_323897.colorGraph G color wanted a).Subgraph // M.IsPerfectMatching} :=
    fun M a =>
      ⟨{ verts := Set.univ
         Adj := fun u v => M.1.Adj u.1 v.1
         adj_sub := fun {u v} h =>
           ⟨M.1.adj_sub h, (M.2.2 _ _ h).trans u.2, (M.2.2 _ _ h.symm).trans v.2⟩
         edge_vert := fun _ => Set.mem_univ _
         symm := ⟨fun _ _ h => h.symm⟩ }, by
        rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
        intro u
        obtain ⟨w, hw, hu⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.1 M.2.1 u.1
        exact ⟨⟨w, (O M.1 M.2 _ _ hw).symm.trans u.2⟩, hw, fun x hx => Subtype.ext (hu x.1 hx)⟩⟩
  let Ψ : ((a : Fin k) →
      {M : (OMA.S_mo_323897.colorGraph G color wanted a).Subgraph // M.IsPerfectMatching}) →
      {M : G.Subgraph // OMA.S_mo_323897.Realizes color wanted M} := fun N =>
    ⟨{ verts := Set.univ
       Adj := fun u v => ∃ a, ∃ (hu : wanted u = a) (hv : wanted v = a),
         (N a).1.Adj ⟨u, hu⟩ ⟨v, hv⟩
       adj_sub := fun {u v} h => by
         obtain ⟨a, hu, hv, h⟩ := h
         exact ((N a).1.adj_sub h).1
       edge_vert := fun _ => Set.mem_univ _
       symm := ⟨fun u v h => by
         obtain ⟨a, hu, hv, h⟩ := h
         exact ⟨a, hv, hu, h.symm⟩⟩ }, by
      refine ⟨SimpleGraph.Subgraph.isPerfectMatching_iff.2 fun u => ?_, ?_⟩
      · obtain ⟨⟨w, hw⟩, h1, h2⟩ :=
          SimpleGraph.Subgraph.isPerfectMatching_iff.1 (N (wanted u)).2 ⟨u, rfl⟩
        refine ⟨w, ⟨wanted u, rfl, hw, h1⟩, ?_⟩
        rintro y ⟨b, hu, hy, h⟩
        subst hu
        exact congrArg Subtype.val (h2 ⟨y, hy⟩ h)
      · rintro u v ⟨a, hu, hv, h⟩
        rw [hu]
        exact ((N a).1.adj_sub h).2.1⟩
  refine ⟨⟨Φ, Ψ, fun M => ?_, fun N => ?_⟩⟩
  · apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · exact (Set.eq_univ_of_forall M.2.1.2).symm
    · funext u v
      apply propext
      exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨wanted u, rfl, (O M.1 M.2 u v h).symm, h⟩⟩
  · funext a
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · exact (Set.eq_univ_of_forall (N a).2.2).symm
    · funext u v
      apply propext
      constructor
      · rintro ⟨b, hu, hv, h⟩
        obtain rfl : b = a := hu.symm.trans u.2
        exact h
      · intro h
        exact ⟨a, u.2, v.2, h⟩
