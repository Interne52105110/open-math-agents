import OMAStatements.S_mo_429946
import Mathlib

/-!
Identify the stated lifting property with formal smoothness, then use the polynomial instance and transitivity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429946.main := by
  constructor
  · intro R σ _ B _ _ I hI
    exact Algebra.FormallySmooth.comp_surjective R (MvPolynomial σ R) I hI
  · intro R A B _ _ _ _ _ _ _ hA hB C _ _ I hI
    have : Algebra.FormallySmooth R A :=
      Algebra.FormallySmooth.of_comp_surjective fun D _ _ J hJ => hA D J hJ
    have : Algebra.FormallySmooth A B :=
      Algebra.FormallySmooth.of_comp_surjective fun D _ _ J hJ => hB D J hJ
    have : Algebra.FormallySmooth R B := Algebra.FormallySmooth.comp R A B
    exact Algebra.FormallySmooth.comp_surjective R B I hI
