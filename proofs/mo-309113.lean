import OMAStatements.S_mo_309113
import Mathlib

/-!
Bound a perversity by induction. Duality reflects the cutoff, so each
nonzero branch reduces to the assumed symmetry of the Betti numbers.
-/

open OMA.S_mo_309113 in
theorem OMA.solution : type_of% @OMA.S_mo_309113.main := by
  have bound (p : ℕ → ℕ) (hp : IsPerversity p) (k : ℕ) (hk : 2 ≤ k) :
      p k ≤ k - 2 := by
    induction k, hk using Nat.le_induction with
    | base => simp [hp.1]
    | succ k hk ih =>
      have := hp.2 k hk
      omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ⟨by decide, ?_⟩⟩
  · intro i x
    fin_cases i <;> fin_cases x <;> simp [cwNotStratified]
  · intro h
    have bad := h 1 0 ⟨0, rfl, by simp [cwNotStratified]⟩ 1 rfl
    simp [cwNotStratified] at bad
  · intro p hp
    refine ⟨bound p hp, ⟨by simp [dualPerv], ?_⟩, ?_, ?_⟩
    · intro k hk
      have := hp.2 k hk
      unfold dualPerv
      omega
    · intro k hk
      have := bound p hp k hk
      unfold dualPerv
      omega
    · intro k hk
      have := bound p hp k hk
      unfold dualPerv
      omega
  · refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, fun _ _ => rfl, ?_⟩
    all_goals
      intro k hk
    · exact ⟨le_rfl, Nat.le_succ _⟩
    · unfold topPerv
      omega
    · unfold lowerMidPerv
      omega
    · unfold upperMidPerv
      omega
    · unfold dualPerv lowerMidPerv upperMidPerv
      omega
  · intro n p b hn hp symm i hi
    have := bound p hp n hn
    have hd : dualPerv p n = n - 2 - p n := rfl
    simp only [ihSuspBetti]
    rcases lt_trichotomy i (n - 1 - p n) with h | h | h
    · rw [if_pos h, if_neg (by omega), if_neg (by omega)]
      rw [symm i (by omega), show n - 1 - i = n - i - 1 by omega]
    · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [symm (i-1) (by omega), show n - 1 - (i-1) = n - i by omega]
  · intro i hi
    interval_cases i <;> decide
