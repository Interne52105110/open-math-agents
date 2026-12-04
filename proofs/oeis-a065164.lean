import OMAStatements.S_oeis_a065164
import Mathlib

/-!
`F` sends `k ≥ 0` to `2 k` and `k < 0` to `2 (-k - 1) + 1`; its inverse sends an even `n` to `n / 2`
and an odd `n` to `-(n / 2) - 1`. The permutation is `a = F ∘ (· + 1) ∘ F⁻¹`, so `a (F k) = F (k + 1)`;
the three explicit formulas are this identity at `k = m`, `k = -1` and `k = -(m + 1) - 1`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a065164.main := by
  obtain ⟨F, hF1, hF2⟩ : ∃ F : ℤ ≃ ℕ, (∀ m : ℕ, F (m : ℤ) = 2 * m) ∧
      (∀ m : ℕ, F (-(m : ℤ) - 1) = 2 * m + 1) := by
    refine ⟨⟨fun k => if 0 ≤ k then 2 * k.toNat else 2 * (-k - 1).toNat + 1,
      fun n => if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ) - 1, ?_, ?_⟩, ?_, ?_⟩
    · intro k
      dsimp only
      split_ifs <;> omega
    · intro n
      dsimp only
      split_ifs <;> omega
    · intro m
      show (if 0 ≤ (m : ℤ) then 2 * (m : ℤ).toNat else 2 * (-(m : ℤ) - 1).toNat + 1) = 2 * m
      split_ifs <;> omega
    · intro m
      show (if 0 ≤ -(m : ℤ) - 1 then 2 * (-(m : ℤ) - 1).toNat
        else 2 * (-(-(m : ℤ) - 1) - 1).toNat + 1) = 2 * m + 1
      split_ifs <;> omega
  have ha : ∀ k : ℤ, (F.symm.trans ((Equiv.addRight (1 : ℤ)).trans F)) (F k) = F (k + 1) := by
    intro k
    simp
  refine ⟨F, F.symm.trans ((Equiv.addRight (1 : ℤ)).trans F), hF1, hF2, ha, ?_, ?_, ?_⟩
  · intro m
    have h := ha (m : ℤ)
    rw [hF1 m, ← Nat.cast_add_one, hF1 (m + 1)] at h
    exact h.trans (by ring)
  · have h := ha (-((0 : ℕ) : ℤ) - 1)
    rw [hF2 0] at h
    have e : -((0 : ℕ) : ℤ) - 1 + 1 = ((0 : ℕ) : ℤ) := by simp
    rw [e, hF1 0] at h
    exact h
  · intro m
    have h := ha (-((m + 1 : ℕ) : ℤ) - 1)
    rw [hF2 (m + 1)] at h
    have e : -((m + 1 : ℕ) : ℤ) - 1 + 1 = -(m : ℤ) - 1 := by
      rw [Nat.cast_add_one]
      ring
    rw [e, hF2 m] at h
    have e2 : 2 * m + 3 = 2 * (m + 1) + 1 := by ring
    rw [e2]
    exact h
