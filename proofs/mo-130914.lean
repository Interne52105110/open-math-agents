import OMAStatements.S_mo_130914
import Mathlib

/-!
Take rho A = sum over i, j of (C (A i j) * X i) acting on pderiv j. It is linear in A, its value on X k is
sum over i of C (A i k) * X i, which gives injectivity by reading coefficients, and the bracket identity is
checked on the variables (derivation_ext), where it reduces to the matrix product formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_130914.main := by
  intro n _
  have key : ∀ (s : Finset (Fin n))
      (g : Fin n → Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ))
      (p : MvPolynomial (Fin n) ℂ), (∑ i ∈ s, g i) p = ∑ i ∈ s, g i p := by
    intro s g p
    have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ)
      (A := MvPolynomial (Fin n) ℂ) (M := MvPolynomial (Fin n) ℂ)) g s) p
    rw [Finset.sum_apply] at h
    exact h
  obtain ⟨f, hf⟩ : ∃ f : Matrix (Fin n) (Fin n) ℂ →
      Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ),
      ∀ A p, f A p = ∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.C (A i j) * MvPolynomial.X i * MvPolynomial.pderiv j p :=
    ⟨fun A => ∑ i : Fin n, ∑ j : Fin n,
      (MvPolynomial.C (A i j) * MvPolynomial.X i) • MvPolynomial.pderiv j,
      fun A p => by simp only [key, Derivation.smul_apply, smul_eq_mul]⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
      Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ), ∀ A, ρ A = f A := by
    refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
    · intro A B
      refine Derivation.ext fun p => ?_
      rw [Derivation.add_apply, hf, hf, hf, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.add_apply, map_add]
      ring
    · intro c A
      refine Derivation.ext fun p => ?_
      rw [RingHom.id_apply, Derivation.smul_apply, hf, hf, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, MvPolynomial.smul_eq_C_mul]
      ring
  have hX : ∀ A k, f A (MvPolynomial.X k) =
      ∑ i : Fin n, MvPolynomial.C (A i k) * MvPolynomial.X i := by
    intro A k
    rw [hf]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one]
    · intro j _ hj
      rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne' hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  refine ⟨ρ, ?_, ?_, fun A p => by rw [hρ, hf]⟩
  · intro A B h
    ext i k
    have := congrArg (fun D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) =>
      MvPolynomial.coeff (Finsupp.single i 1) (D (MvPolynomial.X k))) h
    simpa [hρ, hX, MvPolynomial.coeff_sum, MvPolynomial.coeff_X,
      Finsupp.single_left_inj] using this
  · intro A B
    rw [hρ, hρ, hρ]
    apply MvPolynomial.derivation_ext
    intro k
    have e : ∀ M N : Matrix (Fin n) (Fin n) ℂ,
        ∑ i : Fin n, MvPolynomial.C (N i k) *
          ∑ l : Fin n, MvPolynomial.C (M l i) * (MvPolynomial.X l : MvPolynomial (Fin n) ℂ) =
        ∑ l : Fin n, MvPolynomial.C ((M * N) l k) * MvPolynomial.X l := by
      intro M N
      simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Derivation.commutator_apply, hX, hX, hX, map_sum, map_sum]
    simp only [Derivation.leibniz, MvPolynomial.derivation_C, hX, smul_eq_mul, mul_zero,
      add_zero, e]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.sub_apply, map_sub, sub_mul]
