import OMAStatements.S_mo_439189
import Mathlib

/-!
Base change preserves the quadratic relation and commuting maps.
Compute the eigenvalues on each image first, then apply those
identities to simplify the products of projections.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439189.main := by
  intro V _ _ J h A P Q
  have ha : A.comp A = -LinearMap.id := by
    unfold A
    rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_neg, LinearMap.baseChange_id]
  have ha' (x) : A (A x) = -x := DFunLike.congr_fun ha x
  have hp (x) : A (P x) = Complex.I • P x := by
    simp only [P, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_smul, map_sub, ha', smul_neg, sub_neg_eq_add]
    rw [smul_comm Complex.I, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul,
      sub_neg_eq_add, add_comm]
  have hq (x) : A (Q x) = (-Complex.I) • Q x := by
    simp only [Q, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      map_smul, map_add, ha']
    rw [smul_comm (-Complex.I), smul_add (-Complex.I), smul_smul (-Complex.I), neg_mul, Complex.I_mul_I,
      neg_neg, one_smul, neg_smul, smul_neg, add_comm]
  refine ⟨ha, ?_, ?_, ?_, ?_, LinearMap.ext hp, LinearMap.ext hq, ?_⟩
  · apply LinearMap.ext
    intro x
    change (2 : ℂ)⁻¹ • (P x - Complex.I • A (P x)) = P x
    rw [hp, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, ← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  · apply LinearMap.ext
    intro x
    change (2 : ℂ)⁻¹ • (Q x + Complex.I • A (Q x)) = Q x
    rw [hq, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, ← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  · unfold P Q
    rw [← smul_add, show (LinearMap.id - Complex.I • A) + (LinearMap.id + Complex.I • A) =
      LinearMap.id + LinearMap.id by abel, ← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  · apply LinearMap.ext
    intro x
    change (2 : ℂ)⁻¹ • (Q x - Complex.I • A (Q x)) = 0
    rw [hq, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, sub_self, smul_zero]
  · intro g hg
    have hc : (g.baseChange ℂ).comp A = A.comp (g.baseChange ℂ) := by
      unfold A
      rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_comp]
    have hc' (x) : g.baseChange ℂ (A x) = A (g.baseChange ℂ x) := DFunLike.congr_fun hc x
    constructor <;> apply LinearMap.ext <;> intro x
    · simp [P, hc']
    · simp [Q, hc']
