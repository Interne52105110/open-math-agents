import OMAStatements.S_mo_324640
import Mathlib

/-!
Both identities are polynomial identities in `a, b, c, d, e, x, y`: expand the nine `2 × 2` minors
of the catalecticant matrix, respectively the second partial derivatives of the quartic, and
compare coefficients.
-/

open MvPolynomial OMA.S_mo_324640 in
theorem OMA.solution : type_of% @OMA.S_mo_324640.main := by
  intro K _ _ a b c d e x y
  have hg : gM (minorMatrix (cat a b c d e)) x y = explicitH a b c d e x y / 48 := by
    simp [gM, minorMatrix, cat, explicitH, Fin.sum_univ_three, Matrix.det_fin_two,
      Fin.succAbove]
    ring
  constructor
  · rw [hg]
    ring
  · have hn : ∀ (i : Fin 2) (n : ℕ), pderiv i ((n : ℕ) : MvPolynomial (Fin 2) K) = 0 :=
      fun i n => Derivation.map_natCast _ n
    have h2 : ∀ i : Fin 2, pderiv i (2 : MvPolynomial (Fin 2) K) = 0 := fun i => by
      simpa using hn i 2
    have h3 : ∀ i : Fin 2, pderiv i (3 : MvPolynomial (Fin 2) K) = 0 := fun i => by
      simpa using hn i 3
    have h4 : ∀ i : Fin 2, pderiv i (4 : MvPolynomial (Fin 2) K) = 0 := fun i => by
      simpa using hn i 4
    rw [hg]
    simp [hessDet, quartic, explicitH, h2, h3, h4]
    ring
