import OMAStatements.S_mo_92869
import Mathlib

/-!
Isomorphisms preserve degrees, so vertex-transitivity makes the graph d-regular and the
isomorphism with the complement gives d = (n - 1) - d, i.e. 2 d + 1 = n. The handshake lemma
gives n d = 2 e, so (2 d + 1) d is even, hence d is even and n = 2 d + 1 is 1 mod 4.
-/

theorem OMA.solution : type_of% @OMA.S_mo_92869.main := by
  intro V _ _ G _ htr hψ
  obtain ⟨ψ⟩ := hψ
  have hdeg : ∀ v w, G.degree v = G.degree w := by
    intro v w
    obtain ⟨e, he⟩ := htr v w
    rw [← he, SimpleGraph.Iso.degree_eq]
  have key : ∀ v, 2 * G.degree v + 1 = Fintype.card V := by
    intro v
    have h1 := ψ.degree_eq v
    have h2 := G.degree_compl (ψ v)
    have h3 := hdeg (ψ v) v
    have h4 := G.degree_lt_card_verts v
    omega
  refine ⟨?_, key⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · exact Or.inl h0
  · right
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
    have hs := G.sum_degrees_eq_twice_card_edges
    rw [Finset.sum_congr rfl (fun w _ => hdeg w v), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← key v] at hs
    have hev : Even ((2 * G.degree v + 1) * G.degree v) := ⟨_, hs.trans (two_mul _)⟩
    have hk := key v
    rcases Nat.even_mul.mp hev with ⟨r, hr⟩ | ⟨r, hr⟩ <;> omega
