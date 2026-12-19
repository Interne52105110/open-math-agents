import OMAStatements.S_mo_336103
import Mathlib

/-!
Upper bound: every subset of `S_3` with at least four elements already satisfies `XXX = S_3`
(finite check by kernel evaluation). Lower bound: the three transpositions generate `S_3`
(`Equiv.Perm.closure_isSwap`) but all their triple products are odd, so no `t ≤ 2` works.
-/

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_336103.main := by
  have hup : ∀ X : Finset (Equiv.Perm (Fin 3)), 3 < X.card → X * X * X = Finset.univ := by
    decide +kernel
  refine ⟨fun X hX _ => hup X hX, ?_⟩
  intro t ht
  by_contra hlt
  rw [not_le] at hlt
  have key := ht (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) =>
    ∃ x y : Fin 3, x ≠ y ∧ σ = Equiv.swap x y) ?_ ?_
  · revert key
    decide +kernel
  · have hc : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) =>
        ∃ x y : Fin 3, x ≠ y ∧ σ = Equiv.swap x y).card = 3 := by
      decide +kernel
    omega
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and]
    exact Equiv.Perm.closure_isSwap
