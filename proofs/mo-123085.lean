import OMAStatements.S_mo_123085
import Mathlib

/-!
Componentwise, the i-th entry of R (D u) is the i-th entry of S u divided by d i, because the
factor d j of D u cancels the d j in the denominator of R i j. Multiplying the i-th equation by
d i, which is positive, turns one eigenvalue equation into the other.
-/

theorem OMA.solution : type_of% @OMA.S_mo_123085.main := by
  intro n S R d hd _ hR l u
  have key : ∀ i, (R.mulVec ((Matrix.diagonal d).mulVec u)) i = (S.mulVec u) i / d i := by
    intro i
    have h1 : (R.mulVec ((Matrix.diagonal d).mulVec u)) i =
        ∑ j, R i j * ((Matrix.diagonal d).mulVec u) j := rfl
    have h2 : (S.mulVec u) i = ∑ j, S i j * u j := rfl
    rw [h1, h2, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hi : d i ≠ 0 := (hd i).ne'
    have hj : d j ≠ 0 := (hd j).ne'
    rw [Matrix.mulVec_diagonal, hR i j, div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero hi hj) hi]
    ring
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    rw [key i] at hi
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal] at hi
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
    have h3 := (div_eq_iff (hd i).ne').mp hi
    rw [h3]
    ring
  · intro h
    funext i
    have hi := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal] at hi
    rw [key i]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
    rw [div_eq_iff (hd i).ne', hi]
    ring
