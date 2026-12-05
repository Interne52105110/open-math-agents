import OMAStatements.S_mo_385948
import Mathlib

/-!
The permanent is multilinear in the columns. Taking 0/1 indicator vectors for `l` and `m` gives the
mixed-column matrices; conversely expanding each product of sums over subsets writes the permanent of
`A * diagonal l + B * diagonal m` as a combination of permanents of mixed-column matrices.
-/

theorem OMA.solution : type_of% @OMA.S_mo_385948.main := by
  intro p n _ _ A B _ _
  constructor
  · intro h s
    have hs : OMA.S_mo_385948.mixedColumns A B s =
        A * Matrix.diagonal (fun j => if j ∈ s then 1 else 0) +
          B * Matrix.diagonal (fun j => if j ∈ s then 0 else 1) := by
      ext i j
      simp only [OMA.S_mo_385948.mixedColumns, Matrix.add_apply, Matrix.mul_diagonal]
      by_cases hj : j ∈ s <;> simp [hj]
    rw [hs]
    exact h _ _
  · intro h l m
    have key : ∀ (t : Finset (Fin n)) (σ : Equiv.Perm (Fin n)),
        ∏ i, OMA.S_mo_385948.mixedColumns A B t (σ i) i =
          (∏ i ∈ t, A (σ i) i) * ∏ i ∈ Finset.univ \ t, B (σ i) i := by
      intro t σ
      have hp := Finset.prod_piecewise (Finset.univ : Finset (Fin n)) t (fun i => A (σ i) i)
        (fun i => B (σ i) i)
      rw [Finset.univ_inter] at hp
      rw [← hp]
      rfl
    simp only [Matrix.permanent, Matrix.add_apply, Matrix.mul_diagonal]
    simp_rw [Finset.prod_add]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro t _
    have e : ∀ σ : Equiv.Perm (Fin n),
        (∏ i ∈ t, A (σ i) i * l i) * ∏ i ∈ Finset.univ \ t, B (σ i) i * m i =
          ((∏ i ∈ t, l i) * ∏ i ∈ Finset.univ \ t, m i) *
            ∏ i, OMA.S_mo_385948.mixedColumns A B t (σ i) i := by
      intro σ
      rw [key t σ, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl (fun σ _ => e σ), ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (h t)
