import OMAStatements.S_mo_437374
import Mathlib

/-!
Expand the three second derivatives by the product and power rules.
The linear terms cancel in each cubic summand.
-/

theorem OMA.solution : type_of% @OMA.S_mo_437374.main := by
  intro a
  have two (i : Fin 3) : MvPolynomial.pderiv i (2 : MvPolynomial (Fin 3) ℝ) = 0 := by
    simpa only [Nat.cast_ofNat] using (MvPolynomial.pderiv (R := ℝ) i).map_natCast 2
  have three (i : Fin 3) : MvPolynomial.pderiv i (3 : MvPolynomial (Fin 3) ℝ) = 0 := by
    simpa only [Nat.cast_ofNat] using (MvPolynomial.pderiv (R := ℝ) i).map_natCast 3
  simp only [Fin.sum_univ_succ, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, map_add, map_sub, map_neg,
    Nat.cast_ofNat, two, three]
  simp [Pi.single_apply]
  ring
