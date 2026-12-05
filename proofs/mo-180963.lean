import OMAStatements.S_mo_180963
import Mathlib

/-!
Write n = 2k or n = 2k+1; then n^2+1 is 4k^2+1 or 4(k^2+k)+2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨m, hm⟩ : ∃ m, (2 * k) ^ 2 + 1 = 4 * m + 1 := ⟨k * k, by ring⟩
    rw [hm]
    omega
  · obtain ⟨m, hm⟩ : ∃ m, (2 * k + 1) ^ 2 + 1 = 4 * m + 2 := ⟨k * k + k, by ring⟩
    rw [hm]
    omega
