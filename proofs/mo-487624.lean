import OMAStatements.S_mo_487624
import Mathlib

/-!
The X chart lowers the index by two until the last nonsingular chart.
Use monomials and the sum of the fifth X power and third Y power as witnesses.
-/

open OMA.S_mo_487624 in
theorem OMA.solution : type_of% @OMA.S_mo_487624.main := by
  have step (k : ℕ) (hk : 3 ≤ k) :
      blowupChartX (polyAk k) 2 = polyAk (k - 2) := by
    funext a b
    unfold blowupChartX polyAk
    split_ifs <;> omega
  have final (k : ℕ) (hk : 1 ≤ k) :
      ¬ IsSingularAtOrigin (iterBlowupX2 ((k + 1) / 2) (polyAk k)) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases h : 3 ≤ k
      · rw [show (k + 1) / 2 = (k - 2 + 1) / 2 + 1 by omega, iterBlowupX2, step k h]
        exact ih (k - 2) (by omega) (by omega)
      · interval_cases k <;> simp [IsSingularAtOrigin, dx, iterBlowupX2, blowupChartX, polyAk]
  refine ⟨?_, ?_, ?_⟩
  · intro f
    simp [IsSingularAtOrigin, dx, dy, VanishesOrder]
    constructor
    · rintro ⟨h, hx, hy⟩ i j hij
      have cases : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
      rcases cases with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
    · intro h
      exact ⟨h 0 0 (by decide), h 1 0 (by decide), h 0 1 (by decide)⟩
  · intro k hk
    refine ⟨⟨?_, 0, 2, rfl, by simp [polyAk]⟩, step k, final k hk⟩
    intro i j hij
    unfold polyAk
    split_ifs <;> omega
  · let mon (a b : ℕ) : Poly2 := fun i j => if i = a ∧ j = b then 1 else 0
    have hm (a b : ℕ) : HasMultiplicity (mon a b) (a + b) := by
      refine ⟨?_, a, b, rfl, by simp [mon]⟩
      intro i j h
      simp only [mon]
      split <;> omega
    have hx (a b : ℕ) : blowupChartX (mon a b) (a + b) = mon 0 b := by
      funext i j
      simp only [blowupChartX, mon]
      split_ifs <;> omega
    have h3 : ¬ IsSingularAtOrigin (blowupChartX (mon 3 0) 3) := by
      intro h
      exact (by decide : (1 : ℤ) ≠ 0) h.1
    have h2 : blowupChartX (mon 1 2) 3 = mon 0 2 := hx 1 2
    refine ⟨mon 3 0, mon 3 0, (fun i j => if i = 5 ∧ j = 0 then 1 else mon 0 3 i j), mon 1 2, mon 4 0, mon 0 3,
      hm 3 0, h3, hm 3 0, h3, ?_, ?_, ?_,
      hm 1 2, h2.symm ▸ hm 0 2, ?_, hm 4 0, hm 0 3, ?_⟩
    · refine ⟨?_, 0, 3, rfl, (by decide : (1 : ℤ) ≠ 0)⟩
      intro i j h
      simp only [mon]
      split_ifs <;> omega
    · refine ⟨?_, 2, 0, rfl, (by decide : (1 : ℤ) ≠ 0)⟩
      intro i j h
      simp only [blowupChartX, mon]
      split_ifs <;> omega
    · intro h
      exact (by decide : (1 : ℤ) ≠ 0) h.1
    · rw [h2]
      simp [IsSingularAtOrigin, blowupChartY, mon]
    · exact (show blowupChartX (mon 0 3) 3 = mon 0 3 from hx 0 3).symm ▸ hm 0 3