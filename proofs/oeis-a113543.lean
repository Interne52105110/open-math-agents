import OMAStatements.S_oeis_a113543
import Mathlib

/-!
The identity fails at `n = 0`. The number `0` is not squarefree, and it is not triangle-free
because it is divisible by the triangular number `3`, so the left side and the two subtracted
counts are all `0`. But `0` is both a square and a triangular number, so the last count is `1`,
and the identity would read `0 = 1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a113543.main) := by
  intro h
  have h0 := h 0
  have key : ∀ (p : ℕ → Prop) [DecidablePred p],
      OMA.S_oeis_a113543.countUpTo p 0 = if p 0 then 1 else 0 := by
    intro p _
    unfold OMA.S_oeis_a113543.countUpTo
    rw [zero_add, Finset.range_one, Finset.filter_singleton]
    split_ifs <;> simp
  have hsf : ¬ Squarefree (0 : ℕ) := not_squarefree_zero
  have htf : ¬ OMA.S_oeis_a113543.TriangleFree 0 := by
    intro hT
    unfold OMA.S_oeis_a113543.TriangleFree at hT
    refine hT 3 (dvd_zero 3) (by norm_num) ?_
    unfold OMA.S_oeis_a113543.IsTriangular
    exact ⟨2, by norm_num⟩
  have hst : OMA.S_oeis_a113543.SquareTriangular 0 := by
    unfold OMA.S_oeis_a113543.SquareTriangular OMA.S_oeis_a113543.IsSquare
      OMA.S_oeis_a113543.IsTriangular
    exact ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  have hA : ¬ OMA.S_oeis_a113543.IsA113543 0 := by
    intro hA
    unfold OMA.S_oeis_a113543.IsA113543 at hA
    exact hsf hA.1
  rw [key, key, key, key, if_neg hA, if_neg hsf, if_neg htf, if_pos hst] at h0
  omega
