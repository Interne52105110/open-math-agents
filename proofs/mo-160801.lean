import OMAStatements.S_mo_160801
import Mathlib

/-!
The claim fails already for k = 3. Every simple graph has odd girth at least 3, and the complete
graph on n = N + 6 vertices has minimum degree n - 1. Deleting at most n/100 vertices leaves three
pairwise adjacent vertices, which cannot be properly 2-coloured. Deleting edges: one colour class X
has at least n/2 vertices and all X.card choose 2 edges inside X must be deleted, which is more than
n^2/100.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160801.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 3 le_rfl (1/100) (by norm_num)
  have key := hN (Fin (N+6)) (⊤ : SimpleGraph (Fin (N+6))) (by simp) ?_ ?_
  · simp only [Fintype.card_fin] at key
    rcases key with ⟨R, hR, c, hc⟩ | ⟨F, hF, c, hc⟩
    · have h1 : 100 * R.card ≤ N + 6 := by
        have : (100:ℝ) * R.card ≤ ((N + 6 : ℕ) : ℝ) := by push_cast at hR ⊢; linarith
        exact_mod_cast this
      have h2 : 2 < (Finset.univ \ R).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ,
          Fintype.card_fin]
        omega
      obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp h2
      rw [Finset.mem_sdiff] at ha hb hd
      have e1 := hc a b ha.2 hb.2 ((SimpleGraph.top_adj a b).mpr hab)
      have e2 := hc a d ha.2 hd.2 ((SimpleGraph.top_adj a d).mpr had)
      have e3 := hc b d hb.2 hd.2 ((SimpleGraph.top_adj b d).mpr hbd)
      revert e1 e2 e3
      cases c a <;> cases c b <;> cases c d <;> decide
    · let A := Finset.univ.filter (fun v : Fin (N+6) => c v = true)
      let B := Finset.univ.filter (fun v : Fin (N+6) => ¬ c v = true)
      have hAB : A.card + B.card = N + 6 := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      have hX : ∃ X : Finset (Fin (N+6)), N + 6 ≤ 2 * X.card ∧
          ∀ u ∈ X, ∀ v ∈ X, c u = c v := by
        by_cases hle : B.card ≤ A.card
        · refine ⟨A, by omega, ?_⟩
          intro u hu v hv
          simp only [A, Finset.mem_filter] at hu hv
          rw [hu.2, hv.2]
        · refine ⟨B, by omega, ?_⟩
          intro u hu v hv
          simp only [B, Finset.mem_filter, Bool.not_eq_true] at hu hv
          rw [hu.2, hv.2]
      obtain ⟨X, hXn, hXc⟩ := hX
      have hsub : X.offDiag.image Sym2.mk.uncurry ⊆ F := by
        intro e he
        rw [Finset.mem_image] at he
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := he
        rw [Finset.mem_offDiag] at huv
        obtain ⟨hu, hv, hne⟩ := huv
        by_contra hnot
        exact hc u v ((SimpleGraph.top_adj u v).mpr hne) hnot (hXc u hu v hv)
      have h1 := Finset.card_le_card hsub
      have h2 := Sym2.two_mul_card_image_offDiag X
      rw [Finset.offDiag_card] at h2
      have hmm : X.card ≤ X.card * X.card := Nat.le_mul_self _
      have h3 : X.card * X.card - X.card ≤ 2 * F.card := by
        generalize X.card * X.card = P at h2 hmm ⊢
        omega
      have h4 : ((X.card * X.card - X.card : ℕ) : ℝ) ≤ 2 * (F.card : ℝ) := by exact_mod_cast h3
      rw [Nat.cast_sub hmm] at h4
      push_cast at h4 hF
      have h5 : ((N : ℝ) + 6) ≤ 2 * (X.card : ℝ) := by exact_mod_cast hXn
      have h6 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith [mul_nonneg (sub_nonneg.mpr h5) (by linarith : (0:ℝ) ≤ 2 * X.card + (N + 6) - 2),
        mul_nonneg h6 h6]
  · intro v w hodd
    obtain ⟨r, hr⟩ := hodd
    have : w.length ≠ 1 := by
      intro h1
      exact (SimpleGraph.Walk.adj_of_length_eq_one h1).ne rfl
    omega
  · intro v
    have hd : (⊤ : SimpleGraph (Fin (N+6))).degree v = N + 6 - 1 := by
      rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]
    rw [hd, Fintype.card_fin]
    omega
