import OMAStatements.S_mo_349702
import Mathlib

/-!
Clopen sets of the spectrum are precisely the basic opens of idempotents.
The basic open determines the idempotent uniquely.
-/

open PrimeSpectrum in
theorem OMA.solution : type_of% @OMA.S_mo_349702.main := by
  intro R _
  rw [connectedSpace_iff_clopen, PrimeSpectrum.nonempty_iff_nontrivial]
  apply and_congr_right
  intro _
  constructor
  · intro h e he
    have hi : IsIdempotentElem e := he
    have hc : IsClopen (basicOpen e : Set (PrimeSpectrum R)) :=
      PrimeSpectrum.isClopen_iff.mpr ⟨e, hi, rfl⟩
    rcases h _ hc with hz | ho
    · left
      apply basicOpen_injOn_isIdempotentElem hi IsIdempotentElem.zero
      rw [basicOpen_zero]
      exact SetLike.ext' hz
    · right
      apply basicOpen_injOn_isIdempotentElem hi IsIdempotentElem.one
      rw [basicOpen_one]
      exact SetLike.ext' ho
  · intro h s hs
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
    rcases h e he with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
