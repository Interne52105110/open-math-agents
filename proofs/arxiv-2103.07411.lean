import OMAStatements.S_arxiv_2103_07411
import Mathlib

/-!
For finitely many nonzero vectors there is a linear form vanishing at none of them: the product of
the corresponding nonzero linear forms is a nonzero polynomial over the infinite field, so it has
a non-root. Taking such forms `a` for the `x i` and `b` for the `y i`, the polynomial
`(a . X_inl)^d * (b . X_inr)^e` is bihomogeneous of weight `(d, e)` and nonzero at every point.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07411.main := by
  intro m n r d e x y hx hy
  have key : ∀ (k : ℕ) (u : Fin r → Fin k → ℂ), (∀ i, u i ≠ 0) →
      ∃ a : Fin k → ℂ, ∀ i, ∑ j, a j * u i j ≠ 0 := by
    intro k u hu
    set P : MvPolynomial (Fin k) ℂ :=
      ∏ i, ∑ j, MvPolynomial.X j * MvPolynomial.C (u i j) with hP
    have hev : ∀ a, MvPolynomial.eval a P = ∏ i, ∑ j, a j * u i j := by
      intro a
      simp [hP]
    have hne : P ≠ 0 := by
      rw [hP, Finset.prod_ne_zero_iff]
      intro i _ h0
      apply hu i
      funext j
      have := congrArg (MvPolynomial.eval (Pi.single j 1)) h0
      simpa [Pi.single_apply] using this
    by_contra hcon
    simp only [not_exists, not_forall, not_not] at hcon
    apply hne
    apply MvPolynomial.funext
    intro a
    obtain ⟨i, hi⟩ := hcon a
    rw [hev, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  obtain ⟨a, ha⟩ := key (m + 1) x hx
  obtain ⟨b, hb⟩ := key (n + 1) y hy
  refine ⟨(∑ j, MvPolynomial.C (a j) * MvPolynomial.X (Sum.inl j)) ^ d *
    (∑ l, MvPolynomial.C (b l) * MvPolynomial.X (Sum.inr l)) ^ e, ?_, ?_⟩
  · have h1 : MvPolynomial.IsWeightedHomogeneous OMA.S_arxiv_2103_07411.blockWeight
        (∑ j, MvPolynomial.C (a j) * MvPolynomial.X (Sum.inl j) :
          MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ) (1, 0) :=
      MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j _ =>
        (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl j)).C_mul (a j)
    have h2 : MvPolynomial.IsWeightedHomogeneous OMA.S_arxiv_2103_07411.blockWeight
        (∑ l, MvPolynomial.C (b l) * MvPolynomial.X (Sum.inr l) :
          MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ) (0, 1) :=
      MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun l _ =>
        (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inr l)).C_mul (b l)
    have h3 := (h1.pow d).mul (h2.pow e)
    rwa [show d • ((1, 0) : ℕ × ℕ) + e • (0, 1) = (d, e) by ext <;> simp] at h3
  · intro i
    simp only [map_mul, map_pow, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr]
    exact mul_ne_zero (pow_ne_zero _ (ha i)) (pow_ne_zero _ (hb i))
