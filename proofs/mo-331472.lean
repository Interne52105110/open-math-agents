import OMAStatements.S_mo_331472
import Mathlib

/-!
The product of monic linear factors is monic; reindexing a product over `Fin n` by a
permutation does not change it; and the evaluation of the product at `t` vanishes iff
one factor `t - z i` vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_331472.main := by
  intro n z
  refine ⟨?_, ?_, ?_⟩
  · exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (z i))
  · intro σ
    exact Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (z i))
  · intro t
    rw [OMA.S_mo_331472.divisorPolynomial, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
