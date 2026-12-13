import OMAStatements.S_mo_214734
import Mathlib

/-!
The unit gradient condition reduces the time derivative to negative velocity. Differentiate each square using the mixed derivative hypothesis.
-/

open OMA.S_mo_214734 in
theorem OMA.solution : type_of% @OMA.S_mo_214734.main := by
  intro d F V x t hf hg hd _
  have he : (fun y => deriv (fun τ => F y τ) t) = fun y => -V y t := by
    funext y
    rw [hf, hg, Real.sqrt_one, mul_one]
  rw [he] at hd
  let a := fun i τ => partialSpace (fun y => F y τ) x i
  let b := fun i => partialSpace (fun y => V y t) x i
  have ha (i : Fin d) : HasDerivAt (a i) (-b i) t := by
    have hi := hd i
    unfold partialSpace at hi
    have eq : deriv (fun s => -V (Function.update x i s) t) (x i) =
        -deriv (fun s => V (Function.update x i s) t) (x i) := deriv.neg
    rw [eq] at hi
    exact hi
  have hs : HasDerivAt (fun τ => (1 / 2 : ℝ) * gradSq F x τ)
      (-∑ i, a i t * b i) t := by
    have ht : HasDerivAt (fun τ => ∑ i, a i τ ^ 2)
        (∑ i, (2 * a i t) * (-b i)) t := by
      apply HasDerivAt.fun_sum
      intro i _
      simpa using! (ha i).pow 2
    have eq : (1 / 2 : ℝ) * (∑ i, (2 * a i t) * (-b i)) = -∑ i, a i t * b i := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [← eq]
    exact ht.const_mul _
  exact ⟨hs, by rw [hs.deriv, neg_eq_zero]⟩
