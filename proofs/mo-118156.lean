import OMAStatements.S_mo_118156
import Mathlib

/-!
Modulo two the norm vanishes only at the origin. Divide the first pair by two and swap the pairs to descend on the sum of absolute values.
-/

theorem OMA.solution : type_of% @OMA.S_mo_118156.main := by
  have even : ∀ a b c : ℤ, a ^ 2 - a * b + b ^ 2 = 2 * c → 2 ∣ a ∧ 2 ∣ b := by
    intro a b c h
    have hf : ∀ x y : ZMod 2, x ^ 2 - x * y + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
    have he := congrArg (fun z : ℤ => (z : ZMod 2)) h
    push_cast at he
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul] at he
    obtain ⟨ha, hb⟩ := hf _ _ he
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha, (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb⟩
  intro a b c d
  have aux : ∀ n : ℕ, ∀ a b c d : ℤ, a.natAbs + b.natAbs + c.natAbs + d.natAbs = n →
      a ^ 2 - a * b + b ^ 2 = 2 * (c ^ 2 - c * d + d ^ 2) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    intro n
    induction n using Nat.strongRecOn with | ind n ih =>
    intro a b c d hn he
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := even _ _ _ he
    by_cases hz : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := hz
      have hc : c = 0 := by nlinarith [sq_nonneg (c - d), sq_nonneg d]
      subst c
      have hd : d = 0 := by nlinarith
      simp [hd]
    have hs : c.natAbs + d.natAbs + x.natAbs + y.natAbs < n := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ih _ hs c d x y rfl (by linarith)
    simp
  exact aux _ a b c d rfl
