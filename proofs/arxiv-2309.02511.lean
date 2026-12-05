import OMAStatements.S_arxiv_2309_02511
import Mathlib

/-!
With N = a - 1 the product equals X₂^N * conic^N. Expanding conic^N by the binomial theorem gives a
sum of monomials with exponents k • (X Y) + (N - k) • Z², and only k = N reaches the exponent
(X Y)^N, with coefficient 1. Multiplying by X₂^N shifts the exponent by Z^N.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_02511.main := by
  intro k _ p e d _ _ ha hd hde smooth c a
  have ha' : 2 ≤ a := ha
  have hde' : d - 2 ≤ a - 1 := hde
  have hprod : (X 2 ^ (d - 2) * OMA.S_arxiv_2309_02511.conic c) *
      (X 2 ^ (a - 1 - (d - 2)) * OMA.S_arxiv_2309_02511.conic c ^ (a - 2)) =
      X 2 ^ (a - 1) * OMA.S_arxiv_2309_02511.conic c ^ (a - 1) := by
    rw [show (X 2 : MvPolynomial (Fin 3) k) ^ (a - 1) = X 2 ^ (d - 2) * X 2 ^ (a - 1 - (d - 2)) by
        rw [← pow_add]; congr 1; omega,
      show OMA.S_arxiv_2309_02511.conic c ^ (a - 1) =
        OMA.S_arxiv_2309_02511.conic c ^ (a - 2) * OMA.S_arxiv_2309_02511.conic c by
        rw [← pow_succ]; congr 1; omega]
    ring
  rw [hprod]
  generalize a - 1 = N
  rw [add_comm, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  have hconic : OMA.S_arxiv_2309_02511.conic c =
      monomial (OMA.S_arxiv_2309_02511.xyDegree 1) (1 : k) + monomial (Finsupp.single 2 2) (-c) := by
    rw [OMA.S_arxiv_2309_02511.conic, map_neg, sub_eq_add_neg]
  classical
  rw [hconic, add_pow, coeff_sum, Finset.sum_eq_single N]
  · simp [monomial_pow, OMA.S_arxiv_2309_02511.xyDegree]
  · intro m _ hmN
    rw [← Nat.cast_comm, ← C_eq_coe_nat, coeff_C_mul, monomial_pow, monomial_pow, monomial_mul,
      coeff_monomial, if_neg, mul_zero]
    intro h
    have h0 := congrArg (fun f => f 0) h
    simp [OMA.S_arxiv_2309_02511.xyDegree] at h0
    exact hmN h0
  · intro h
    simp at h
