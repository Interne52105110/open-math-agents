import OMAStatements.S_mo_323087
import Mathlib

/-!
The hypothesis says that `p` lies in the vanishing ideal of the zero locus of `I`. By Hilbert's
Nullstellensatz over the algebraically closed field `ℂ` this ideal is the radical of `I`, which is
`I` itself because `I` is radical.
-/

theorem OMA.solution : type_of% @OMA.S_mo_323087.main := by
  intro σ _ I hI p hp
  have h : p ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I) := hp
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hI.radical] at h
  exact h
