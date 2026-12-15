import OMAStatements.S_mo_271412
import Mathlib

/-!
Orbit-stabilizer identifies the asserted minimum with the given lower bound.
The split representation attains it in every example.
-/

open OMA.S_mo_271412 in
theorem OMA.solution : type_of% @OMA.S_mo_271412.main := by
  have minimum (Q : QuotientStackData) (d : ℤ)
      (h : d = Q.dimX - Q.dimOrbit) : IsMinTrdeg Q d := by
    rw [h]
    exact ⟨Q.trdeg_ge_moduli, Q.splitRep, Q.splitRep_trdeg⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    have e : stackDim Q + Q.dimStab = Q.dimX - Q.dimOrbit := by
      unfold stackDim
      have := Q.orbit_stab
      omega
    have uniq (d : ℤ) (h : IsMinTrdeg Q d) : d = stackDim Q + Q.dimStab := by
      obtain ⟨lo, r, hr⟩ := h
      have := lo Q.splitRep
      have := Q.splitRep_trdeg
      have := Q.trdeg_ge_moduli r
      omega
    exact ⟨minimum Q _ e, uniq, fun d h => by have := uniq d h; omega,
      fun h => minimum Q _ (by omega)⟩
  · intro A B
    have := A.orbit_stab
    have := B.orbit_stab
    constructor
    · simp only [stackDim, prodStack]
      omega
    · apply minimum
      simp only [stackDim, prodStack]
      omega
  · intro Q z hz
    have := Q.orbit_stab
    constructor
    · simp only [stackDim, rigidifyStack]
      omega
    · apply minimum
      simp only [stackDim, rigidifyStack]
      omega
  · intro g r d hg hr hd B C
    refine ⟨?_, minimum B _ ?_, ?_, rfl, minimum C _ ?_⟩ <;>
      dsimp [C, B, rigidifyStack, stackDim, bunStackData] <;> omega
  · intro n hn
    refine ⟨rfl, minimum _ _ ?_, minimum _ _ rfl⟩
    exact (sub_zero _).symm
