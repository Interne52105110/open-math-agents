import OMAStatements.S_mo_313721
import Mathlib

/-!
For a spanning path collection, the concatenation L of the paths is duplicate free and covers V,
so its length is card V. Each path is nonempty, so the edge count plus the number of paths is
the length of L. Since V is nonempty there is at least one path, giving the bound card V - 1,
with equality exactly when there is a single path, which is then a Hamiltonian path.
-/

theorem OMA.solution : type_of% @OMA.S_mo_313721.main := by
  intro V _ _ G
  classical
  have key : ∀ ps : List (List V), (∀ p ∈ ps, p ≠ []) →
      OMA.S_mo_313721.edgeCount ps + ps.length = ps.flatten.length := by
    intro ps
    induction ps with
    | nil => intro _; simp [OMA.S_mo_313721.edgeCount]
    | cons p ps ih =>
      intro hps
      have hp : p ≠ [] := hps p (List.mem_cons_self)
      have ih' := ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
      have hlen : 0 < p.length := List.length_pos_iff.mpr hp
      simp only [OMA.S_mo_313721.edgeCount, List.map_cons, List.sum_cons, List.length_cons,
        List.flatten_cons, List.length_append] at ih' ⊢
      omega
  have hcard : ∀ L : List V, L.Nodup → (∀ v, v ∈ L) → L.length = Fintype.card V := by
    intro L hn hall
    rw [← List.toFinset_card_of_nodup hn]
    have : L.toFinset = Finset.univ :=
      Finset.eq_univ_of_forall (fun v => List.mem_toFinset.mpr (hall v))
    rw [this, Finset.card_univ]
  have bound : ∀ paths, OMA.S_mo_313721.IsSpanningPathCollection G paths →
      OMA.S_mo_313721.edgeCount paths + paths.length = Fintype.card V := by
    intro paths hP
    obtain ⟨h1, h2, h3⟩ := hP
    rw [key paths (fun p hp => (h1 p hp).1), hcard _ h2 h3]
  have npos : ∀ paths, OMA.S_mo_313721.IsSpanningPathCollection G paths →
      0 < paths.length := by
    intro paths hP
    obtain ⟨-, -, h3⟩ := hP
    rcases paths with _ | ⟨p, ps⟩
    · exact absurd (h3 (Classical.arbitrary V)) (by simp)
    · exact Nat.succ_pos _
  have hc : 0 < Fintype.card V := Fintype.card_pos
  refine ⟨fun paths hP => ?_, ⟨?_, ?_⟩⟩
  · have := bound paths hP
    have := npos paths hP
    omega
  · rintro ⟨paths, hP, he⟩
    have hb := bound paths hP
    have hn := npos paths hP
    have hl : paths.length = 1 := by omega
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨h1, h2, h3⟩ := hP
    refine ⟨p, (h1 p (List.mem_singleton_self p)).2, ?_, ?_⟩
    · simpa using h2
    · simpa using h3
  · rintro ⟨p, hch, hnd, hall⟩
    have hP : OMA.S_mo_313721.IsSpanningPathCollection G [p] := by
      refine ⟨?_, by simpa using hnd, by simpa using hall⟩
      intro q hq
      rw [List.mem_singleton] at hq
      subst hq
      exact ⟨List.ne_nil_of_mem (hall (Classical.arbitrary V)), hch⟩
    refine ⟨[p], hP, ?_⟩
    have := bound [p] hP
    simp only [List.length_singleton] at this
    omega
