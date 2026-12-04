import OMAStatements.S_arxiv_2404_17458
import Mathlib

/-!
Reindex the sum over edges and sides by the incidence equivalence: the sum of c e times the
shear of d becomes a sum over faces and corners. The first identity is then a sign change,
the second a cyclic rearrangement in each face, checked by expanding the three corners.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_17458.main := by
  intro F E _ _ edge a b
  have key : ∀ c d : E → ℝ, ∑ e : E, c e * OMA.S_arxiv_2404_17458.shear edge d e =
      ∑ f : F, ∑ j : Fin 3, c (edge (f, j)).1 *
        (d (edge (f, j + 2)).1 - d (edge (f, j + 1)).1) := by
    intro c d
    simp only [OMA.S_arxiv_2404_17458.shear, Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv edge.symm _ _ (fun x => by simp only [Prod.mk.eta, Equiv.apply_symm_apply])
  have hneg : ∑ f : F, ∑ j : Fin 3, a (edge (f, j)).1 *
        (b (edge (f, j + 2)).1 - b (edge (f, j + 1)).1) =
      -∑ f : F, ∑ j : Fin 3, a (edge (f, j)).1 *
        (b (edge (f, j + 1)).1 - b (edge (f, j + 2)).1) := by
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro f _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    ring
  constructor
  · simp only [OMA.S_arxiv_2404_17458.faceForm]
    rw [key, hneg]
    ring
  · simp only [OMA.S_arxiv_2404_17458.faceForm]
    rw [key]
    congr 1
    apply Finset.sum_congr rfl
    intro f _
    have h1 : (1 : Fin 3) + 1 = 2 := by decide
    have h2 : (1 : Fin 3) + 2 = 0 := by decide
    have h3 : (2 : Fin 3) + 1 = 0 := by decide
    have h4 : (2 : Fin 3) + 2 = 1 := by decide
    simp only [Fin.sum_univ_three, zero_add, h1, h2, h3, h4]
    ring
