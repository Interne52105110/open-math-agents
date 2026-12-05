import OMAStatements.S_mo_270853
import Mathlib

/-!
A solution forces equal data at equal nodes. Conversely, with consistent data, the Lagrange interpolant
`P` on the set of distinct nodes has degree less than the number of nodes, which is at most `m < n + 1`,
so the Vandermonde sum is `P.eval (v i) = nodeValue v b (v i) = b i`. Its coefficients give a solution.
-/

theorem OMA.solution : type_of% @OMA.S_mo_270853.main := by
  intro m n a b hmn _ v
  have key : (∀ i j, v i = v j → b i = b j) → ∀ s : Finset ℂ, (∀ z, z ∈ s ↔ ∃ i, v i = z) →
      ∀ i, ∑ j : Fin (n + 1), v i ^ j.val *
        (Lagrange.interpolate s id (OMA.S_mo_270853.nodeValue v b)).coeff j.val = b i := by
    intro hc s hs i
    have hsv : s = Finset.univ.image v := by
      ext z
      simp only [hs, Finset.mem_image, Finset.mem_univ, true_and]
    have hcard : s.card ≤ m := by
      rw [hsv]
      exact Finset.card_image_le.trans (by simp)
    have hinj : Set.InjOn id (s : Set ℂ) := fun _ _ _ _ h => h
    have hdeg : (Lagrange.interpolate s id (OMA.S_mo_270853.nodeValue v b)).natDegree < n + 1 :=
      lt_of_le_of_lt (Polynomial.natDegree_le_of_degree_le (Lagrange.degree_interpolate_le _ hinj))
        (by omega)
    have hvi : v i ∈ s := (hs _).2 ⟨i, rfl⟩
    calc ∑ j : Fin (n + 1), v i ^ j.val *
          (Lagrange.interpolate s id (OMA.S_mo_270853.nodeValue v b)).coeff j.val
        = ∑ k ∈ Finset.range (n + 1),
            (Lagrange.interpolate s id (OMA.S_mo_270853.nodeValue v b)).coeff k * v i ^ k := by
          rw [Fin.sum_univ_eq_sum_range (fun k => v i ^ k *
            (Lagrange.interpolate s id (OMA.S_mo_270853.nodeValue v b)).coeff k)]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = (Lagrange.interpolate s id (OMA.S_mo_270853.nodeValue v b)).eval (v i) :=
          (Polynomial.eval_eq_sum_range' hdeg _).symm
      _ = OMA.S_mo_270853.nodeValue v b (v i) := Lagrange.eval_interpolate_at_node _ hinj hvi
      _ = b i := by
          have h : ∃ j, v j = v i := ⟨i, rfl⟩
          simp only [OMA.S_mo_270853.nodeValue]
          rw [dif_pos h]
          exact hc _ _ h.choose_spec
  constructor
  · rintro ⟨x, hx⟩
    have hc : ∀ i j, v i = v j → b i = b j := by
      intro i j h
      rw [← hx i, ← hx j, h]
    exact ⟨hc, key hc⟩
  · rintro ⟨hc, hs⟩
    refine ⟨fun j => (Lagrange.interpolate (Finset.univ.image v) id
      (OMA.S_mo_270853.nodeValue v b)).coeff j.val, hs _ ?_⟩
    intro z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
