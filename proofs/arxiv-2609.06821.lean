import OMAStatements.S_arxiv_2609_06821
import Mathlib

/-!
Handshake lemma plus the tree edge count give that the sum of (degree - 2) over all vertices
is -2. Splitting this sum into leaves (each term -1) and internal vertices gives the first
claim; when every internal degree is 3 each internal term is 1, which gives the second.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_06821.main := by
  intro V _ T _ hT leaves internal
  classical
  have h1 : ∑ v, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  have h2 : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hsum : ∑ v, ((T.degree v : ℤ) - 2) = -2 := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, h1, Finset.sum_const, Finset.card_univ, ← h2,
      nsmul_eq_mul]
    push_cast
    ring
  have hsplit : ∑ v, ((T.degree v : ℤ) - 2) =
      ∑ v ∈ leaves, ((T.degree v : ℤ) - 2) + ∑ v ∈ internal, ((T.degree v : ℤ) - 2) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hleaf : ∑ v ∈ leaves, ((T.degree v : ℤ) - 2) = -(leaves.card : ℤ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)), Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    intro v hv
    rw [(Finset.mem_filter.mp hv).2]
    norm_num
  refine ⟨by linarith, fun h3 => ?_⟩
  have hint : ∑ v ∈ internal, ((T.degree v : ℤ) - 2) = (internal.card : ℤ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)), Finset.sum_const, nsmul_eq_mul, mul_one]
    intro v hv
    rw [h3 v hv]
    norm_num
  linarith
