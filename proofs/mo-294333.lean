import OMAStatements.S_mo_294333
import Mathlib

/-!
Expand the derivative of the flux difference. Symmetry cancels the double sums. In dimension one integrate the resulting derivative.
-/

open OMA.S_mo_294333 in
theorem OMA.solution : type_of% @OMA.S_mo_294333.main := by
  constructor
  · intro n L a u v x h hu hv hU hV
    have cross : (∑ i, partialDeriv i v x * flux L u x i) =
        ∑ i, partialDeriv i u x * flux L v x i := by
      simp only [flux, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [h.apply i j]
      ring
    have diff (i : Fin n) :
        partialDeriv i (fun y => v y * flux L u y i - u y * flux L v y i) x =
        partialDeriv i v x * flux L u x i + v x * partialDeriv i (fun y => flux L u y i) x -
        (partialDeriv i u x * flux L v x i + u x * partialDeriv i (fun y => flux L v y i) x) := by
      have hh := (((hv i).hasDerivAt.mul (hU i).hasDerivAt).sub
        ((hu i).hasDerivAt.mul (hV i).hasDerivAt)).deriv
      simpa only [Function.update_eq_self, partialDeriv] using! hh
    unfold ellipticOp divOp
    simp only [diff, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, cross]
    ring
  · intro a b u v l q hu hv hU hV hint
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => v t * (l t * deriv u t) - u t * (l t * deriv v t)) ?_ hint
    intro x hx
    convert (((hv x hx).hasDerivAt.mul (hU x hx).hasDerivAt).sub
      ((hu x hx).hasDerivAt.mul (hV x hx).hasDerivAt)) using 1
    · rfl
    · ring
