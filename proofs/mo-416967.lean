import OMAStatements.S_mo_416967
import Mathlib

/-!
The word derivative of an exponential of the phase multiplies it by the product of the
frequencies along the word (induction on the word, one-variable chain rule along each
coordinate line). Multiplying back by the inverse exponential gives the symbol; the last
part follows from the product of `I * ξ j` along a word being `I ^ length` times the product.
-/

theorem OMA.solution : type_of% @OMA.S_mo_416967.main := by
  intro n s x ξ
  have key : ∀ (j : Fin n) (y : OMA.S_mo_416967.Space n) (t : ℝ),
      OMA.S_mo_416967.phase ξ (OMA.S_mo_416967.coordinateLine j y t)
        = OMA.S_mo_416967.phase ξ y + t * ξ j := by
    intro j y t
    simp only [OMA.S_mo_416967.phase, OMA.S_mo_416967.coordinateLine, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hR : ∀ w : List (Fin n),
      OMA.S_mo_416967.wordDerivative w (fun y => Real.exp (OMA.S_mo_416967.phase ξ y))
        = fun y => (w.map ξ).prod * Real.exp (OMA.S_mo_416967.phase ξ y) := by
    intro w
    induction w with
    | nil => funext y; simp [OMA.S_mo_416967.wordDerivative]
    | cons j w ih =>
      rw [OMA.S_mo_416967.wordDerivative, ih]
      funext y
      simp only [OMA.S_mo_416967.partialDerivative, key]
      have hd : HasDerivAt
          (fun t : ℝ => (w.map ξ).prod * Real.exp (OMA.S_mo_416967.phase ξ y + t * ξ j))
          ((w.map ξ).prod * (Real.exp (OMA.S_mo_416967.phase ξ y + 0 * ξ j) * (1 * ξ j))) 0 :=
        ((((hasDerivAt_id' (x := (0:ℝ))).mul_const (ξ j)).const_add
          (OMA.S_mo_416967.phase ξ y)).exp).const_mul _
      rw [hd.deriv, zero_mul, add_zero, one_mul, List.map_cons, List.prod_cons]
      ring
  have hp : ∀ w : List (Fin n), (w.map (fun j => Complex.I * (ξ j : ℂ))).prod
      = Complex.I ^ w.length * (w.map (fun j => (ξ j : ℂ))).prod := by
    intro w
    induction w with
    | nil => simp
    | cons j w ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
        pow_succ]
      ring
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp only [OMA.S_mo_416967.differentialOperator, OMA.S_mo_416967.symbol, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.exp_neg]
    linear_combination (a w x * (w.map ξ).prod) * inv_mul_cancel₀ (Real.exp_pos
      (OMA.S_mo_416967.phase ξ x)).ne'
  · intro a q
    have hC : ∀ w : List (Fin n),
        OMA.S_mo_416967.wordDerivative w
          (fun y => Complex.exp (q * (OMA.S_mo_416967.phase ξ y : ℂ)))
          = fun y => (w.map (fun j => q * (ξ j : ℂ))).prod
              * Complex.exp (q * (OMA.S_mo_416967.phase ξ y : ℂ)) := by
      intro w
      induction w with
      | nil => funext y; simp [OMA.S_mo_416967.wordDerivative]
      | cons j w ih =>
        rw [OMA.S_mo_416967.wordDerivative, ih]
        funext y
        simp only [OMA.S_mo_416967.partialDerivative, key]
        have h1 : HasDerivAt (fun t : ℝ => OMA.S_mo_416967.phase ξ y + t * ξ j) (1 * ξ j) 0 :=
          ((hasDerivAt_id' (x := (0:ℝ))).mul_const (ξ j)).const_add _
        have hd : HasDerivAt
            (fun t : ℝ => (w.map (fun j => q * (ξ j : ℂ))).prod
              * Complex.exp (q * ((OMA.S_mo_416967.phase ξ y + t * ξ j : ℝ) : ℂ)))
            ((w.map (fun j => q * (ξ j : ℂ))).prod
              * (Complex.exp (q * ((OMA.S_mo_416967.phase ξ y + 0 * ξ j : ℝ) : ℂ))
                * (q * ((1 * ξ j : ℝ) : ℂ)))) 0 :=
          ((h1.ofReal_comp.const_mul q).cexp).const_mul _
        rw [hd.deriv, zero_mul, add_zero, one_mul, List.map_cons, List.prod_cons]
        ring
    simp only [OMA.S_mo_416967.differentialOperator, OMA.S_mo_416967.symbol, hC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Complex.exp_neg]
    linear_combination (a w x * (w.map (fun j => q * (ξ j : ℂ))).prod)
      * inv_mul_cancel₀ (Complex.exp_ne_zero (q * (OMA.S_mo_416967.phase ξ x : ℂ)))
  · intro a m
    simp only [OMA.S_mo_416967.symbol, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hp, (Finset.mem_filter.mp hw).2]
    ring
