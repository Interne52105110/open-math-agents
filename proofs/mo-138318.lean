import OMAStatements.S_mo_138318
import Mathlib

/-!
Conjugating the imaginary scalar reverses its sign. The sum and difference recover the generators, giving both inclusions of the generated star algebras.
-/

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_138318.main := by
  intro A _ _ _ _ x y hx hy T
  have ht : star T = x - I • y := by
    simp [T, star_smul, hx, hy, sub_eq_add_neg]
  have h₁ : x = ((2 : ℂ)⁻¹) • (T + star T) := by
    rw [ht, show T + (x - I • y) = (2 : ℂ) • x by unfold T; rw [two_smul]; abel,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  have h₂ : y = (-(I / 2)) • (T - star T) := by
    rw [ht, show T - (x - I • y) = (2 : ℂ) • I • y by unfold T; rw [two_smul]; abel,
      smul_smul, smul_smul, show -(I / 2) * 2 * I = 1 by
        rw [neg_mul, div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), neg_mul, I_mul_I, neg_neg],
      one_smul]
  refine ⟨h₁, h₂, le_antisymm (StarAlgebra.adjoin_le ?_) (StarAlgebra.adjoin_le ?_)⟩
  · let S := StarAlgebra.adjoin ℂ ({T} : Set A)
    have hm : T ∈ S := StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton T)
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [h₁]
      exact S.smul_mem (S.add_mem hm (S.star_mem' hm)) _
    · rw [Set.mem_singleton_iff.mp hz, h₂]
      exact S.smul_mem (S.sub_mem hm (S.star_mem' hm)) _
  · let S := StarAlgebra.adjoin ℂ ({x, y} : Set A)
    have mx : x ∈ S := StarAlgebra.subset_adjoin ℂ _ (by simp)
    have my : y ∈ S := StarAlgebra.subset_adjoin ℂ _ (by simp)
    exact Set.singleton_subset_iff.mpr (S.add_mem mx (S.smul_mem my I))
