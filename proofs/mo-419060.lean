import OMAStatements.S_mo_419060
import Mathlib

/-!
For the first part, the diagonal matrices with entries `1 + i * t` depend continuously on `t` and
equal the identity at `t = 0`, so they lie in `U` for infinitely many `t`. Avoiding the finitely
many values `0` and `-1 / i`, the entries are nonzero and pairwise distinct, so the determinant is
nonzero and the characteristic polynomial, a product of distinct linear factors, is separable.
For the second part, the characteristic polynomial of the block matrix is the square of the
characteristic polynomial of `A`, which has positive degree, so it is not squarefree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_419060.main := by
  constructor
  · intro K _ _ n U hU h1
    classical
    have hcont : Continuous fun t : K =>
        Matrix.diagonal (fun i : Fin n => 1 + ((i : ℕ) : K) * t) :=
      Continuous.matrix_diagonal
        (continuous_pi fun i => continuous_const.add (continuous_const.mul continuous_id))
    have e0 : Matrix.diagonal (fun i : Fin n => 1 + ((i : ℕ) : K) * 0) =
        (1 : Matrix (Fin n) (Fin n) K) := by
      simp only [mul_zero, add_zero, Matrix.diagonal_one]
    have hpre : (fun t : K => Matrix.diagonal (fun i : Fin n => 1 + ((i : ℕ) : K) * t)) ⁻¹' U
        ∈ nhds (0 : K) := by
      apply (hU.preimage hcont).mem_nhds
      show Matrix.diagonal (fun i : Fin n => 1 + ((i : ℕ) : K) * 0) ∈ U
      rw [e0]
      exact h1
    have hinf := infinite_of_mem_nhds (0 : K) hpre
    obtain ⟨t, htU, htF⟩ := hinf.exists_notMem_finset
      (insert 0 (Finset.univ.image fun i : Fin n => -(((i : ℕ) : K))⁻¹))
    have ht0 : t ≠ 0 := fun h => htF (by
      rw [h]
      exact Finset.mem_insert_self _ _)
    have hne : ∀ i : Fin n, 1 + ((i : ℕ) : K) * t ≠ 0 := by
      intro i hi
      by_cases hi0 : ((i : ℕ) : K) = 0
      · rw [hi0, zero_mul, add_zero] at hi
        exact one_ne_zero hi
      · apply htF
        apply Finset.mem_insert_of_mem
        apply Finset.mem_image.mpr
        refine ⟨i, Finset.mem_univ i, ?_⟩
        have h2 : ((i : ℕ) : K) * t = -1 := by linear_combination hi
        have h3 : t = -(((i : ℕ) : K))⁻¹ := by
          calc t = (((i : ℕ) : K))⁻¹ * (((i : ℕ) : K) * t) := by
                rw [inv_mul_cancel_left₀ hi0]
            _ = -(((i : ℕ) : K))⁻¹ := by rw [h2, mul_neg, mul_one]
        exact h3.symm
    have hinj : Function.Injective fun i : Fin n => 1 + ((i : ℕ) : K) * t := by
      intro i j hij
      have h2 : ((i : ℕ) : K) * t = ((j : ℕ) : K) * t := add_left_cancel hij
      have h3 : ((i : ℕ) : K) = ((j : ℕ) : K) := mul_right_cancel₀ ht0 h2
      exact Fin.ext (Nat.cast_injective h3)
    refine ⟨fun i => 1 + ((i : ℕ) : K) * t, htU, ?_, ?_⟩
    · rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hne i
    · rw [Matrix.charpoly_diagonal]
      exact Polynomial.separable_prod_X_sub_C_iff.mpr hinj
  · intro K _ n hn A hsep
    rw [Matrix.charpoly_fromBlocks_zero₁₂] at hsep
    have hunit : IsUnit A.charpoly := hsep.squarefree A.charpoly (dvd_refl _)
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdeg
    omega
