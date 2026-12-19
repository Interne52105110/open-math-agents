import OMAStatements.S_mo_503658
import Mathlib

/-!
Parts 1 and 2 are Mathlib lemmas. For part 3, equality of the eigenspace with the maximal
generalized eigenspace is forced by the dimension count, and conversely `ker g^2 = ker g`
for `g = f - μ` makes every `ker g^n` equal to `ker g`. For part 4 we factor
`p = (X - μ)^m q` with `q(μ) ≠ 0`; then `reverse p = (-μ)^m (X - μ⁻¹)^m reverse q` and
`reverse q` does not vanish at `μ⁻¹`. The rest is the injection into the eigenspace.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_503658.main := by
  intro F _ V _ _ _ f μ
  have key : ∀ p : F[X], p ≠ 0 → ∀ c : F, c ≠ 0 →
      p.reverse.rootMultiplicity c⁻¹ = p.rootMultiplicity c := by
    intro p hp c hc
    obtain ⟨q, hpq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp c
    have hqc : q.eval c ≠ 0 := fun h => hdvd (dvd_iff_isRoot.mpr h)
    let _ : Invertible c := invertibleOfNonzero hc
    have hrq : (reverse q).eval c⁻¹ ≠ 0 := by
      intro h
      apply hqc
      have h' : eval₂ (RingHom.id F) (⅟c) (reverse q) = 0 := by
        rw [invOf_eq_inv]
        exact h
      exact (eval₂_reverse_eq_zero_iff (RingHom.id F) c q).mp h'
    have h1 : reverse (1 : F[X]) = 1 := by
      rw [← C_1, reverse_C]
    have hX : reverse (X : F[X]) = 1 := by
      rw [← one_mul (X : F[X]), reverse_mul_X, h1]
    have hlin : reverse (X - C c) = C (-c) * (X - C c⁻¹) := by
      have hm : C (-c) * C c⁻¹ = -1 := by
        rw [← C_mul, neg_mul, mul_inv_cancel₀ hc, C_neg, C_1]
      rw [sub_eq_add_neg, ← C_neg, reverse_add_C, hX, natDegree_X]
      linear_combination hm
    have hpow : ∀ n : ℕ, reverse ((X - C c) ^ n) = (C (-c)) ^ n * (X - C c⁻¹) ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero, pow_zero, h1, one_mul]
      | succ n ih => rw [pow_succ, reverse_mul_of_domain, ih, hlin]; ring
    have hnr : ¬ IsRoot ((C (-c)) ^ (p.rootMultiplicity c) * reverse q) c⁻¹ := by
      intro h
      rw [IsRoot.def, eval_mul, eval_pow, eval_C] at h
      rcases mul_eq_zero.mp h with h | h
      · exact pow_ne_zero _ (neg_ne_zero.mpr hc) h
      · exact hrq h
    have hne : (C (-c)) ^ (p.rootMultiplicity c) * reverse q ≠ 0 := by
      intro h
      apply hnr
      rw [h]
      exact eval_zero
    conv_lhs => rw [hpq]
    rw [reverse_mul_of_domain, hpow]
    have hre : (C (-c)) ^ (p.rootMultiplicity c) * (X - C c⁻¹) ^ (p.rootMultiplicity c) *
        reverse q = ((C (-c)) ^ (p.rootMultiplicity c) * reverse q) *
        (X - C c⁻¹) ^ (p.rootMultiplicity c) := by ring
    rw [hre, rootMultiplicity_mul_X_sub_C_pow hne, rootMultiplicity_eq_zero hnr, zero_add]
  refine ⟨LinearMap.finrank_maxGenEigenspace_eq f μ,
    fun k => LinearMap.finrank_genEigenspace_le f μ k, ?_, ?_⟩
  · constructor
    · intro h
      have heq : f.eigenspace μ = f.maxGenEigenspace μ :=
        Submodule.eq_of_le_of_finrank_eq Module.End.eigenspace_le_maxGenEigenspace
          (by rw [h, LinearMap.finrank_maxGenEigenspace_eq])
      apply le_antisymm
      · exact ((f.genEigenspace μ).monotone le_top).trans heq.ge
      · exact (f.genEigenspace μ).monotone one_le_two
    · intro h
      have h2' : f.genEigenspace μ ((2 : ℕ) : ℕ∞) = f.eigenspace μ := by exact_mod_cast h
      have P : ∀ n : ℕ, ∀ x : V, ((f - μ • 1) ^ (n + 1)) x = 0 → (f - μ • 1) x = 0 := by
        intro n
        induction n with
        | zero =>
          intro x hx
          rw [zero_add, pow_one] at hx
          exact hx
        | succ n ih =>
          intro x hx
          apply ih
          have hy : ((f - μ • (1 : Module.End F V)) ^ 2)
              (((f - μ • (1 : Module.End F V)) ^ n) x) = 0 := by
            rw [← Module.End.mul_apply, ← pow_add]
            rwa [show 2 + n = n + 1 + 1 by omega]
          have hmem : ((f - μ • (1 : Module.End F V)) ^ n) x ∈ f.genEigenspace μ ((2 : ℕ) : ℕ∞) :=
            Module.End.mem_genEigenspace_nat.mpr (LinearMap.mem_ker.mpr hy)
          rw [h2', Module.End.eigenspace_def, LinearMap.mem_ker] at hmem
          rw [pow_succ', Module.End.mul_apply]
          exact hmem
      have hle : f.maxGenEigenspace μ ≤ f.eigenspace μ := by
        intro x hx
        rw [Module.End.mem_maxGenEigenspace] at hx
        obtain ⟨k, hk⟩ := hx
        rw [Module.End.eigenspace_def, LinearMap.mem_ker]
        apply P k
        rw [pow_succ', Module.End.mul_apply, hk, map_zero]
      have heq := le_antisymm hle Module.End.eigenspace_le_maxGenEigenspace
      rw [← heq, LinearMap.finrank_maxGenEigenspace_eq]
  · intro hμ
    have hrev := key f.charpoly (LinearMap.charpoly_monic f).ne_zero μ hμ
    refine ⟨hrev, ?_⟩
    intro M _ _ _ ι hι hfi P₀ P₂ h0 h2
    refine ⟨?_, rootMultiplicity_eq_zero h0, rootMultiplicity_eq_zero h2⟩
    rw [hrev]
    have hrange : LinearMap.range ι ≤ f.eigenspace μ := by
      rintro _ ⟨x, rfl⟩
      exact Module.End.mem_eigenspace_iff.mpr (hfi x)
    calc Module.finrank F M = Module.finrank F (LinearMap.range ι) :=
          (LinearMap.finrank_range_of_inj hι).symm
      _ ≤ Module.finrank F (f.eigenspace μ) := Submodule.finrank_mono hrange
      _ ≤ f.charpoly.rootMultiplicity μ := LinearMap.finrank_eigenspace_le f μ
