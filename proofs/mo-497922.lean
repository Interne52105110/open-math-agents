import OMAStatements.S_mo_497922
import Mathlib

/-!
Take u = (1,0), v = (1,2), so det = 2. The nef equations give a 2 = a 0 and a 3 = a 1,
so every nef a splits as ![a 0, 0, a 0, 0] + ![0, a 1, 0, a 1], two nef classes.
Extremality forces one of the two summands to vanish, hence a is a segment.
-/

theorem OMA.solution : type_of% @OMA.S_mo_497922.main := by
  refine ⟨(1, 0), (1, 2), ?_, ?_, ?_, ?_, ?_⟩
  · show Nat.Coprime 1 0
    exact Nat.coprime_one_left _
  · show Nat.Coprime 1 2
    exact Nat.coprime_one_left _
  · show (0 : ℤ) < 1 * 2 - 0 * 1
    decide
  · show (1 * 2 - 0 * 1 : ℤ).natAbs ≠ 1
    decide
  rintro a ⟨⟨hnn, h1, h2⟩, hne, hext⟩
  have h1' : a 0 + a 1 - a 2 - a 3 = 0 := by simpa using h1
  have h2' : a 1 * 2 - a 3 * 2 = 0 := by simpa using h2
  have e3 : a 3 = a 1 := by linarith
  have e0 : a 2 = a 0 := by linarith
  have hbn : OMA.S_mo_497922.nef (1, 0) (1, 2) ![a 0, 0, a 0, 0] := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> exact hnn 0
    · simp
    · simp
  have hcn : OMA.S_mo_497922.nef (1, 0) (1, 2) ![0, a 1, 0, a 1] := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> exact hnn 1
    · simp
    · simp
  have hsum : ![a 0, 0, a 0, 0] + ![0, a 1, 0, a 1] = a := by
    funext i
    fin_cases i
    · simp
    · simp
    · simp [e0]
    · simp [e3]
  obtain ⟨t, -, hb⟩ := hext _ _ hbn hcn hsum
  have k0 : a 0 = t * a 0 := congrFun hb 0
  have k1 : (0 : ℝ) = t * a 1 := congrFun hb 1
  by_cases h : a 1 = 0
  · right
    have ha0 : 0 < a 0 := by
      refine lt_of_le_of_ne (hnn 0) (fun h0 => hne ?_)
      funext i
      fin_cases i <;> simp <;> linarith
    refine ⟨h, by rw [e3]; exact h, ha0, by rw [e0]; exact ha0⟩
  · left
    have ht : t = 0 := by
      rcases mul_eq_zero.mp k1.symm with h' | h'
      · exact h'
      · exact absurd h' h
    rw [ht, zero_mul] at k0
    have ha1 : 0 < a 1 := lt_of_le_of_ne (hnn 1) (Ne.symm h)
    refine ⟨k0, by rw [e0]; exact k0, ha1, by rw [e3]; exact ha1⟩
