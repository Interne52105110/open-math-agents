import OMAStatements.S_mo_10449
import Mathlib

/-!
B is finite (finite module over a finite ring). Let P be the product of X - b over all b in B:
it is monic and vanishes on all of B, and it has positive degree (otherwise P = 1, which does
not vanish at 0). So P + 1 is monic and takes the value 1 at every point of B.
-/

theorem OMA.solution : type_of% @OMA.S_mo_10449.main := by
  intro A B _ _ _ _ _ _
  have hB : Finite B := Module.finite_of_finite A
  have _ : Fintype B := Fintype.ofFinite B
  let P : Polynomial B := ∏ c : B, (Polynomial.X - Polynomial.C c)
  have hPm : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C c)
  have hP0 : ∀ b : B, P.eval b = 0 := by
    intro b
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp)
  have hdeg : (1 : Polynomial B).degree < P.degree := by
    rw [Polynomial.degree_one]
    by_contra h
    rw [not_lt, hPm.degree_le_zero_iff_eq_one] at h
    have h0 := hP0 0
    rw [h, Polynomial.eval_one] at h0
    exact one_ne_zero h0
  refine ⟨P + 1, hPm.add_of_left hdeg, fun b => ?_⟩
  rw [Polynomial.eval_add, hP0 b, Polynomial.eval_one, zero_add]
  exact one_ne_zero
