import OMAStatements.S_mo_503992
import Mathlib

/-!
The statement is false. Take m = 1, n = 0 and f = X 0, so that atInfinity 1 f is the constant
single (-1) 1 and every hypothesis on the empty family of roots is vacuous. The weight of X 0 is
zero, so the degree bound forces q = 0 and X 0 = p ^ 2, which is impossible: specialising to
one variable gives X = g ^ 2 in ℂ[X], and comparing degrees gives 1 = 2 * deg g.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503992.main) := by
  intro h
  obtain ⟨p, q, hf, hdeg⟩ := h 1 0 (MvPolynomial.X 0) (HahnSeries.single (-((1 : ℕ) : ℤ)) (1 : ℂ))
    Fin.elim0 one_pos (HahnSeries.single_ne_zero one_ne_zero)
    (by simp [OMA.S_mo_503992.atInfinity]) (fun i => i.elim0) (fun i => i.elim0)
  have hR : MvPolynomial.weightedTotalDegree' (![0, 1] : Fin 2 → ℕ)
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) = 0 := by
    simp [MvPolynomial.weightedTotalDegree', MvPolynomial.support_X, Finsupp.weight_single]
  have hq : q = 0 := by
    by_contra hq
    rw [hR, MvPolynomial.weightedTotalDegree_coe _ q hq] at hdeg
    have h2 : MvPolynomial.weightedTotalDegree (![0, 1] : Fin 2 → ℕ) q + max (2 * 1) (2 * 0) ≤ 0 :=
      WithBot.coe_le_coe.mp hdeg
    omega
  subst hq
  rw [add_zero] at hf
  have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![Polynomial.X, (0 : Polynomial ℂ)]) hf
  rw [MvPolynomial.aeval_X, map_pow] at h1
  have h3 := congrArg Polynomial.natDegree h1
  rw [Matrix.cons_val_zero, Polynomial.natDegree_X, Polynomial.natDegree_pow] at h3
  omega
