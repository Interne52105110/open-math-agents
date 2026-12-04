import OMAStatements.S_mo_369917
import Mathlib

/-!
A decomposition needs at least two pieces on each side: with none the union is empty, with one
the translate of that piece is everything, so the piece is everything and meets every other piece.
Swapping the two families gives P G n m from P G m n. Hence m + n = 7 with m, n at least 2
leaves (2,5), (3,4), (4,3), (5,2), and the last two reduce to the first two by the swap.
-/

open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_369917.main := by
  intro G _ h
  have L1 : ∀ m n : ℕ, OMA.S_mo_369917.P G m n → 2 ≤ m := by
    intro m n ⟨A, x, y, hne, hd, _, hx, hy⟩
    by_contra hm
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · have h1 : (1 : G) ∈ ⋃ i, x i • A (Sum.inl i) := by rw [hx]; exact Set.mem_univ _
      obtain ⟨i, _⟩ := Set.mem_iUnion.1 h1
      exact i.elim0
    · have hA : ∀ g : G, g ∈ A (Sum.inl 0) := by
        intro g
        have h1 : x 0 • g ∈ ⋃ i, x i • A (Sum.inl i) := by rw [hx]; exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h1
        rw [Subsingleton.elim i 0] at hi
        exact Set.smul_mem_smul_set_iff.1 hi
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h1 : (1 : G) ∈ ⋃ j, y j • A (Sum.inr j) := by rw [hy]; exact Set.mem_univ _
        obtain ⟨j, _⟩ := Set.mem_iUnion.1 h1
        exact j.elim0
      · obtain ⟨g, hg⟩ := hne (Sum.inr ⟨0, hn⟩)
        have hdis : Disjoint (A (Sum.inl 0)) (A (Sum.inr ⟨0, hn⟩)) :=
          hd (Set.mem_univ _) (Set.mem_univ _) Sum.inl_ne_inr
        exact Set.disjoint_left.1 hdis (hA g) hg
  have L2 : ∀ m n : ℕ, OMA.S_mo_369917.P G m n → OMA.S_mo_369917.P G n m := by
    intro m n ⟨A, x, y, hne, hd, hU, hx, hy⟩
    refine ⟨fun k => A k.swap, y, x, fun k => hne _, ?_, ?_, hy, hx⟩
    · intro k _ l _ hkl
      exact hd (Set.mem_univ _) (Set.mem_univ _)
        (fun h => hkl (by rw [← Sum.swap_swap k, h, Sum.swap_swap]))
    · rw [← hU]
      ext g
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k.swap, hk⟩
      · rintro ⟨k, hk⟩
        exact ⟨k.swap, by rwa [Sum.swap_swap]⟩
  obtain ⟨⟨m, n, hmn, hP⟩, _⟩ := h
  have hm := L1 m n hP
  have hn := L1 n m (L2 m n hP)
  obtain rfl | rfl | rfl | rfl : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  · obtain rfl : n = 5 := by omega
    exact Or.inl hP
  · obtain rfl : n = 4 := by omega
    exact Or.inr hP
  · obtain rfl : n = 3 := by omega
    exact Or.inr (L2 4 3 hP)
  · obtain rfl : n = 2 := by omega
    exact Or.inl (L2 5 2 hP)
