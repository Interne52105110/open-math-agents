import OMAStatements.S_mo_491461
import Mathlib

/-!
A Bezout identity splits each element into two multiples. The same identity kills the intersection.
-/

theorem OMA.solution : type_of% @OMA.S_mo_491461.main := by
  intro A _ m n h
  obtain ⟨u, v, huv⟩ := h.isCoprime
  have splitx (x : A) : u • (m • x) + v • (n • x) = x := by
    rw [← natCast_zsmul x m, ← natCast_zsmul x n, ← mul_smul, ← mul_smul,
      ← add_smul, huv, one_smul]
  constructor
  · apply eq_bot_iff.mpr
    intro x hx
    change m • x = 0 ∧ n • x = 0 at hx
    have e := splitx x
    rw [hx.1, hx.2, smul_zero, smul_zero, zero_add] at e
    exact AddSubgroup.mem_bot.mpr e.symm
  · apply le_antisymm
    · apply sup_le
      · intro x hx
        change (m * n) • x = 0
        rw [mul_comm, mul_smul, show m • x = 0 from hx, smul_zero]
      · intro x hx
        change (m * n) • x = 0
        rw [mul_smul, show n • x = 0 from hx, smul_zero]
    · intro x hx
      change (m * n) • x = 0 at hx
      refine AddSubgroup.mem_sup.mpr ⟨v • (n • x), ?_, u • (m • x), ?_,
        (add_comm _ _).trans (splitx x)⟩
      · change m • (v • (n • x)) = 0
        rw [smul_comm m v, ← mul_smul, hx, smul_zero]
      · change n • (u • (m • x)) = 0
        rw [smul_comm n u, ← mul_smul, mul_comm n m, hx, smul_zero]
