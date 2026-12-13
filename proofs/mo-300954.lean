import OMAStatements.S_mo_300954
import Mathlib

/-!
The separable polynomial X^m - 1 annihilates both matrix and operator.
This gives semisimplicity, and applying the power to an eigenvector gives a root of unity.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_300954.main := by
  intro n m A hm hA
  have hp : Squarefree ((X : ℂ[X]) ^ m - 1) := by
    simpa using (separable_X_pow_sub_C (n := m) (1 : ℂ)
      (by exact_mod_cast hm.ne') one_ne_zero).squarefree
  have hd : minpoly ℂ A ∣ (X : ℂ[X]) ^ m - 1 :=
    minpoly.dvd ℂ A (by simp [hA])
  have ht : A.toLin' ^ m = 1 := by
    change (Matrix.toLinAlgEquiv' A) ^ m = 1
    rw [← map_pow, hA, map_one]
  refine ⟨?_, ⟨hd, fun x hx => hp x (dvd_trans hx hd)⟩, ?_⟩
  · intro μ v hv he
    have h : Module.End.HasEigenvector A.toLin' μ v :=
      ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩
    have eq := h.pow_apply m
    rw [ht, Module.End.one_apply] at eq
    have hμ : μ ^ m = 1 :=
      smul_left_injective ℂ hv (eq.symm.trans (one_smul ℂ v).symm)
    refine ⟨hμ, ?_⟩
    apply (pow_left_inj₀ (norm_nonneg μ) zero_le_one hm.ne').mp
    rw [← norm_pow, hμ, norm_one, one_pow]
  · have hs : Module.End.IsSemisimple A.toLin' :=
      Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp (by simp [ht])
    exact hs.iSup_eigenspace_eq_top
