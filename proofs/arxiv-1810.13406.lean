import OMAStatements.S_arxiv_1810_13406
import Mathlib

/-!
For each k let cut k be the product over the edges crossing between k and k + 1. Then cut 0 is the
outgoing product at 0 and cut n the incoming product at n + 1. For k + 1 ≤ n, cut k and cut (k + 1)
are the incoming and outgoing products at k + 1 times the same product M over the edges jumping over
k + 1, so their difference lies in the vertex ideal. Induction on k concludes.
-/

open OMA.S_arxiv_1810_13406 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_13406.main := by
  intro E V edges src dst label n h
  let cut : ℕ → MvPolynomial V ℚ := fun k =>
    ∏ e ∈ edges.filter (fun e => src e ≤ k ∧ k < dst e), MvPolynomial.X (label e)
  have h0 : cut 0 = edgeProduct label (outgoing edges src 0) := by
    show ∏ e ∈ edges.filter (fun e => src e ≤ 0 ∧ 0 < dst e), MvPolynomial.X (label e) =
      ∏ e ∈ edges.filter (fun e => src e = 0), MvPolynomial.X (label e)
    congr 1
    apply Finset.filter_congr
    intro e he
    have := h e he
    omega
  have hn : cut n = edgeProduct label (incoming edges dst (n + 1)) := by
    show ∏ e ∈ edges.filter (fun e => src e ≤ n ∧ n < dst e), MvPolynomial.X (label e) =
      ∏ e ∈ edges.filter (fun e => dst e = n + 1), MvPolynomial.X (label e)
    congr 1
    apply Finset.filter_congr
    intro e he
    have := h e he
    omega
  have step : ∀ k, k + 1 ≤ n → cut k - cut (k + 1) ∈ vertexIdeal edges src dst label n := by
    intro k hk
    let M : MvPolynomial V ℚ :=
      ∏ e ∈ edges.filter (fun e => src e < k + 1 ∧ k + 1 < dst e), MvPolynomial.X (label e)
    have s1 : (edges.filter (fun e => src e ≤ k ∧ k < dst e)).filter (fun e => dst e = k + 1)
        = edges.filter (fun e => dst e = k + 1) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro e he
      have := h e he
      omega
    have s2 : (edges.filter (fun e => src e ≤ k ∧ k < dst e)).filter (fun e => ¬ dst e = k + 1)
        = edges.filter (fun e => src e < k + 1 ∧ k + 1 < dst e) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro e he
      have := h e he
      omega
    have s3 : (edges.filter (fun e => src e ≤ k + 1 ∧ k + 1 < dst e)).filter
        (fun e => src e = k + 1) = edges.filter (fun e => src e = k + 1) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro e he
      have := h e he
      omega
    have s4 : (edges.filter (fun e => src e ≤ k + 1 ∧ k + 1 < dst e)).filter
        (fun e => ¬ src e = k + 1) = edges.filter (fun e => src e < k + 1 ∧ k + 1 < dst e) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro e he
      have := h e he
      omega
    have ha : cut k = (∏ e ∈ edges.filter (fun e => dst e = k + 1), MvPolynomial.X (label e)) *
        ∏ e ∈ edges.filter (fun e => src e < k + 1 ∧ k + 1 < dst e), MvPolynomial.X (label e) := by
      rw [← s1, ← s2]
      exact (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    have hb : cut (k + 1) =
        (∏ e ∈ edges.filter (fun e => src e = k + 1), MvPolynomial.X (label e)) *
        ∏ e ∈ edges.filter (fun e => src e < k + 1 ∧ k + 1 < dst e), MvPolynomial.X (label e) := by
      rw [← s3, ← s4]
      exact (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    have key : cut k - cut (k + 1) = (edgeProduct label (incoming edges dst (k + 1)) -
        edgeProduct label (outgoing edges src (k + 1))) * M := by
      rw [ha, hb, sub_mul]
      rfl
    rw [key]
    exact Ideal.mul_mem_right M _ (Ideal.subset_span ⟨k + 1, by omega, hk, rfl⟩)
  have chain : ∀ k, k ≤ n → Ideal.Quotient.mk (vertexIdeal edges src dst label n) (cut 0) =
      Ideal.Quotient.mk (vertexIdeal edges src dst label n) (cut k) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [ih (by omega)]
      exact Ideal.Quotient.eq.mpr (step k hk)
  rw [← h0, ← hn]
  exact chain n le_rfl
