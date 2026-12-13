import OMAStatements.S_mo_223519
import Mathlib

/-!
Expand the genus polynomials over the rationals. Cancellation separates the
two characters, and the scaled powers combine into a power of one.
-/

open OMA.S_mo_223519 in
theorem OMA.solution : type_of% @OMA.S_mo_223519.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp [aHat1, aHat2, hirzebruchL1, hirzebruchL2]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · norm_num
  · intro p
    unfold aHat1 hirzebruchL1
    ring
  · intro a b p ha hp h
    have e := congrArg Prod.fst h
    change b + a * (-p / 24) = b + a * (p / 3) at e
    exact hp (by linarith [mul_left_cancel₀ ha (add_left_cancel e)])
  · norm_num [hirzebruchL1, aHat1]
  · have h : aHat1 (-48) = 2 := by norm_num [aHat1]
    refine ⟨h, by norm_num [phStarAHat, h], fun n => ?_⟩
    rw [h, ← mul_pow]
    norm_num
