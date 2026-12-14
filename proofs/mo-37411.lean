import OMAStatements.S_mo_37411
import Mathlib

/-!
Separate a punctured set and restore the missing point to both sides. If no puncture disconnects, use two distinct punctures. A finite family would have a minimal member, which can itself be split.
-/

open Set OMA.S_mo_37411 in
theorem OMA.solution : type_of% @OMA.S_mo_37411.main := by
  intro X _ _ _
  have split (S : Set X) (hc : IsPreconnected S) (hi : S.Infinite) :
      ∃ A B : Set X, (A ⊂ S ∧ A.Infinite ∧ IsConnected A) ∧
        (B ⊂ S ∧ B.Infinite ∧ IsConnected B) ∧ A ∪ B = S := by
    by_cases h : ∀ x ∈ S, IsPreconnected (S \ {x})
    · obtain ⟨x, hx, y, hy, hxy⟩ := hi.nontrivial
      have del (z : X) (hz : z ∈ S) :
          S \ {z} ⊂ S ∧ (S \ {z}).Infinite ∧ IsConnected (S \ {z}) := by
        have hin := hi.sdiff (finite_singleton z)
        exact ⟨⟨sdiff_subset, fun sub => (sub hz).2 rfl⟩, hin, hin.nonempty, h z hz⟩
      exact ⟨_, _, del x hx, del y hy, by ext; simp; grind⟩
    push Not at h
    obtain ⟨x, hx, h⟩ := h
    rw [isPreconnected_closed_iff] at h
    unfold Set.Nonempty at h
    push Not at h
    obtain ⟨F, G, hF, hG, cover, ⟨a, ha⟩, ⟨b, hb⟩, sep⟩ := h
    have side (U V : Set X) (cu : IsClosed U) (hv : IsClosed V) (cov : S ⊆ insert x U ∪ insert x V)
        (dis : ∀ z ∈ S, z ∈ insert x U → z ∈ insert x V → z = x)
        (u v : X) (hu : u ∈ S ∧ u ≠ x ∧ u ∈ U) (hy : v ∈ S ∧ v ≠ x ∧ v ∈ V) :
        S ∩ insert x U ⊂ S ∧ (S ∩ insert x U).Infinite ∧ IsConnected (S ∩ insert x U) := by
      have px : x ∈ S ∩ insert x U := ⟨hx, mem_insert _ _⟩
      have pc : IsPreconnected (S ∩ insert x U) := by
        have aux (A B : Set X) (ca : IsClosed A) (cb : IsClosed B)
            (ab : S ∩ insert x U ⊆ A ∪ B) (xa : x ∈ A)
            (nb : ((S ∩ insert x U) ∩ B).Nonempty) :
            ((S ∩ insert x U) ∩ (A ∩ B)).Nonempty := by
          obtain ⟨z, ⟨zs, zu⟩, zb⟩ := nb
          obtain ⟨w, ws, wa, wu, wb⟩ := isPreconnected_closed_iff.mp hc
            (A ∪ insert x V) (insert x U ∩ B) (ca.union (show IsClosed (insert x V) by rw [insert_eq]; exact isClosed_singleton.union hv))
            ((show IsClosed (insert x U) by rw [insert_eq]; exact isClosed_singleton.union cu).inter cb)
            (by
              intro t ht
              rcases cov ht with tu | tv
              · rcases ab ⟨ht, tu⟩ with ta | tb
                · exact Or.inl (Or.inl ta)
                · exact Or.inr ⟨tu, tb⟩
              · exact Or.inl (Or.inr tv))
            ⟨x, hx, Or.inl xa⟩ ⟨z, zs, zu, zb⟩
          exact ⟨w, ⟨ws, wu⟩, wa.elim id (fun hw => (dis w ws wu hw).symm ▸ xa), wb⟩
        apply isPreconnected_closed_iff.mpr
        intro A B ca cb ab na nb
        rcases ab px with xa | xb
        · exact aux A B ca cb ab xa nb
        · rw [inter_comm A B]
          exact aux B A cb ca (union_comm A B ▸ ab) xb na
      refine ⟨⟨inter_subset_left, fun sub => hy.2.1 (dis v hy.1 (sub hy.1).2
        (mem_insert_of_mem _ hy.2.2))⟩, pc.infinite_of_nontrivial ?_, ⟨x, px⟩, pc⟩
      exact ⟨u, ⟨hu.1, mem_insert_of_mem _ hu.2.2⟩, x, px, hu.2.1⟩
    simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff, mem_union, subset_def] at cover ha hb sep
    refine ⟨_, _, side F G hF hG ?_ ?_ a b (by grind) (by grind),
      side G F hG hF ?_ ?_ b a (by grind) (by grind), ?_⟩
    · intro z hz; simp; grind
    · intro z hz; simp; grind
    · intro z hz; simp; grind
    · intro z hz; simp; grind
    · ext z; simp; grind
  have inf : Infinite X := PreconnectedSpace.infinite
  obtain ⟨A, B, ha, hb, he⟩ := split univ isPreconnected_univ infinite_univ
  refine ⟨⟨A, B, ha, hb, he⟩, ?_⟩
  intro fin
  obtain ⟨S, hs, hmin⟩ := fin.exists_minimal ⟨A, ha⟩
  obtain ⟨T, _, ht, _, _⟩ := split S hs.2.2.2 hs.2.1
  exact ht.1.2 (hmin (show T ∈ properInfiniteConnected X from
    ⟨ht.1.trans hs.1, ht.2⟩) ht.1.1)
