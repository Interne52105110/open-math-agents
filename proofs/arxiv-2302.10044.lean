import OMAStatements.S_arxiv_2302_10044
import Mathlib

/-!
Push each scalar into the single coefficients, swap the two finite sums, and collect the
coefficients of each basis element single g⁻¹ using additivity of single.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10044.main := by
  intro G _ _ x
  unfold OMA.S_arxiv_2302_10044.characterIdempotent
  simp_rw [Finset.smul_sum, MonoidAlgebra.smul_single, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hs : ∀ (s : Finset (MulChar G ℂ)) (c : MulChar G ℂ → ℂ),
      ∑ χ ∈ s, MonoidAlgebra.single g⁻¹ (c χ) = MonoidAlgebra.single g⁻¹ (∑ χ ∈ s, c χ) :=
    fun s c => (map_sum (MonoidAlgebra.singleAddHom g⁻¹) c s).symm
  rw [hs, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun χ _ => by ring
