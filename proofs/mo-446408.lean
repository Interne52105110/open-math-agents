import OMAStatements.S_mo_446408
import Mathlib

/-!
From the anticommutation relation, `d j * e i = δ_{ij} - e i * d j`, so
`(A i j / 2) • (e i * d j - d j * e i) = A i j • (e i * d j) - δ_{ij} (A i j / 2) • 1`.
Summing over `i, j`, the antisymmetrized sum is the original double sum minus `(tr A / 2) • 1`,
which gives the claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_446408.main := by
  intro n V _ _ e d h A B
  have key : ∀ i j : Fin n, (A i j / 2) • (e i * d j - d j * e i)
      = A i j • (e i * d j) - (if i = j then (A i j / 2) • (1 : Module.End ℂ V) else 0) := by
    intro i j
    have h1 : d j * e i = (if i = j then (1 : Module.End ℂ V) else 0) - e i * d j := by
      rw [← h i j]
      abel
    rw [h1]
    split_ifs with hij
    · module
    · module
  have hsum : ∀ i : Fin n, ∑ j, (A i j / 2) • (e i * d j - d j * e i)
      = ∑ j, A i j • (e i * d j) - (A i i / 2) • (1 : Module.End ℂ V) := by
    intro i
    simp only [key, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [hsum, Finset.sum_sub_distrib]
  have ht : ∑ i, (A i i / 2) • (1 : Module.End ℂ V) = (A.trace / 2) • (1 : Module.End ℂ V) := by
    rw [← Finset.sum_smul, ← Finset.sum_div]
    rfl
  rw [ht]
  abel
