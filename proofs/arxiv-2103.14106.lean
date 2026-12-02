import OMAStatements.S_arxiv_2103_14106
import Mathlib

/-!
The homogeneous submodule of degree m is the set of polynomials supported on the
monomials of degree m, which is linearly equivalent to the finitely supported
functions on that set of monomials. That set is the finset finsuppAntidiag of
Finset.univ, whose cardinality is (n + m - 1).choose m. Both claims are instances.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14106.main := by
  intro K _ n d hn _
  have hgen : ∀ m : ℕ, OMA.S_arxiv_2103_14106.hilbert K n m = (n + m - 1).choose m := by
    intro m
    have hset : {e : Fin n →₀ ℕ | e.degree = m} =
        ((Finset.univ : Finset (Fin n)).finsuppAntidiag m : Set (Fin n →₀ ℕ)) := by
      ext e
      simp [Finsupp.degree_eq_sum]
    unfold OMA.S_arxiv_2103_14106.hilbert
    rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported, hset,
      LinearEquiv.finrank_eq (AddMonoidAlgebra.supportedEquivFinsupp _),
      Module.finrank_finsupp_self]
    exact (Fintype.card_coe _).trans (by
      rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin])
  refine ⟨hgen d, ?_⟩
  rw [hgen (d + 1)]
  congr 1
  omega
