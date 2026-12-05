import OMAStatements.S_mo_391272
import Mathlib

/-!
The degree bound and the values at the d+1 negative nodes force L to equal the Lagrange
interpolant, so the interpolant can be replaced by L. Then divisibility by (X - C a)^k is
divisibility of the Taylor shift by X^k, i.e. vanishing of its first k coefficients.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_391272.main := by
  intro d L I hdeg hval n k
  have hL : L = Lagrange.interpolate Finset.univ (fun i : Fin (d+1) => -((i.val+1 : ℕ) : ℚ))
      (fun i => (-1 : ℚ)^d * I (i.val+1)) := by
    apply Lagrange.eq_interpolate_of_eval_eq
    · intro i _ j _ hij
      exact Fin.ext (Nat.succ_injective (Nat.cast_injective (neg_injective hij)))
    · rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le hdeg)
        (by exact_mod_cast Nat.lt_succ_self d)
    · intro i _
      exact hval (i.val+1) (Nat.succ_pos _)
  rw [← hL, taylor_apply, Polynomial.X_sub_C_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
