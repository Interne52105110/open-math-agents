import OMAStatements.S_mo_151573
import Mathlib

/-!
Three facts about 2 × 2 integer matrices.

* A matrix with equal diagonal entries `a` and equal off-diagonal entries `b` that is idempotent
  satisfies `2ab = b` and `a² + b² = a`; over the integers `2a - 1 ≠ 0`, so `b = 0` and then
  `a = 0` or `a = 1`: the matrix is `0` or `1`.
* If all entries of `f` equal `a` and all entries of `g` equal `b`, the top left entry of `f * g`
  is `2ab`, which is never `1`.
* The two diagonal matrix units are complementary orthogonal idempotents, and neither has equal
  diagonal entries.
-/

theorem OMA.solution : type_of% @OMA.S_mo_151573.main := by
  have ext2 : ∀ x y : OMA.S_mo_151573.M, x 0 0 = y 0 0 → x 0 1 = y 0 1 → x 1 0 = y 1 0 →
      x 1 1 = y 1 1 → x = y := by
    intro x y h00 h01 h10 h11
    refine Matrix.ext ?_
    exact Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩
  have e00 : (1 : OMA.S_mo_151573.M) 0 0 = 1 := Matrix.one_apply_eq 0
  have e11 : (1 : OMA.S_mo_151573.M) 1 1 = 1 := Matrix.one_apply_eq 1
  have e01 : (1 : OMA.S_mo_151573.M) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have e10 : (1 : OMA.S_mo_151573.M) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro m hs hm
    obtain ⟨hs1, hs2⟩ := hs
    have h00 := congrFun (congrFun hm 0) 0
    have h01 := congrFun (congrFun hm 0) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    rw [← hs1] at h01
    rw [← hs2] at h00
    have hb : m 0 1 * (2 * m 0 0 - 1) = 0 := by linear_combination h01
    have hb0 : m 0 1 = 0 := by
      rcases mul_eq_zero.mp hb with h | h
      · exact h
      · omega
    rw [hb0] at h00
    have ha : m 0 0 * (m 0 0 - 1) = 0 := by linear_combination h00
    rcases mul_eq_zero.mp ha with h | h
    · left
      exact ext2 m 0 h hb0 (hs2.symm.trans hb0) (hs1.symm.trans h)
    · right
      have h1 : m 0 0 = 1 := sub_eq_zero.mp h
      exact ext2 m 1 (h1.trans e00.symm) (hb0.trans e01.symm)
        ((hs2.symm.trans hb0).trans e10.symm) ((hs1.symm.trans h1).trans e11.symm)
  · rintro ⟨f, g, hf, hg, hfg, -⟩
    have h00 := congrFun (congrFun hfg 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, e00, hf 0 1, hg 1 0] at h00
    omega
  · refine ⟨!![1, 0; 0, 0], !![0, 0; 0, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro h
      have h1 := h.1
      simp at h1
    · intro h
      have h1 := h.1
      simp at h1
