import OMAStatements.S_mo_436975
import Mathlib

/-!
For Hermitian A the characteristic polynomial is the product of (X - λᵢ) over the real
eigenvalues, so the multiplicity of the root 0 is the number Z of zero eigenvalues, while the
rank is the number of nonzero eigenvalues, n - Z. The coefficients below degree m all vanish
iff X^m divides the characteristic polynomial iff m ≤ Z. With m = n - r this reads rank ≤ r.
-/

theorem OMA.solution : type_of% @OMA.S_mo_436975.main := by
  intro n r A hA
  have hp0 : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have key : ∀ m, (∀ j < m, A.charpoly.coeff j = 0) ↔
      m ≤ Fintype.card {i // hA.eigenvalues i = 0} := by
    intro m
    have hZ : A.charpoly.rootMultiplicity 0 = Fintype.card {i // hA.eigenvalues i = 0} := by
      rw [← Polynomial.count_roots, hA.roots_charpoly_eq_eigenvalues, Multiset.count_map,
        Fintype.card_subtype, Finset.card_def, Finset.filter_val]
      congr 1
      apply Multiset.filter_congr
      intro i _
      rw [eq_comm, Function.comp_apply, RCLike.ofReal_eq_zero]
    rw [← hZ, Polynomial.le_rootMultiplicity_iff hp0, map_zero, sub_zero,
      Polynomial.X_pow_dvd_iff]
  rw [key, hA.rank_eq_card_non_zero_eigs]
  have h1 := Fintype.card_subtype_compl (fun i => hA.eigenvalues i = 0)
  have h2 := Fintype.card_subtype_le (fun i => hA.eigenvalues i = 0)
  rw [Fintype.card_fin] at h1 h2
  have e : Fintype.card {i // hA.eigenvalues i ≠ 0} =
      Fintype.card {i // ¬ hA.eigenvalues i = 0} := rfl
  omega
