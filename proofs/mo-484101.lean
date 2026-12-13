import OMAStatements.S_mo_484101
import Mathlib

/-!
Use the integral equation to differentiate a primitive expression for the solution.
Multiplication by the inverse exponential makes it constant. Then telescope the finite recursion.
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_484101.main := by
  constructor
  · intro ξ s φ hc he t ht
    let a := ξ ^ 2 / 2
    let F (x : ℝ) := - (a : ℂ) * (∫ r in s..x, φ r) + φ s
    let E (x : ℝ) := Complex.exp ((a * (x - s) : ℝ) : ℂ)
    have hF (x : ℝ) (hx : s ≤ x) : φ x = F x := sub_eq_iff_eq_add.mp (he x hx)
    have hd (x : ℝ) (hx : s ≤ x) : HasDerivAt (fun y => F y * E y) 0 x := by
      have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s x)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
      have k : HasDerivAt E (E x * (a : ℂ)) x := by
        have d : HasDerivAt (fun y => a * (y - s)) a x := by
          simpa using ((hasDerivAt_id' x).sub_const s).const_mul a
        exact d.ofReal_comp.cexp
      have d : HasDerivAt F (-(a : ℂ) * φ x) x :=
        (h.const_mul (-(a : ℂ))).add_const (φ s)
      convert! d.mul k using 1
      rw [hF x hx]
      ring
    have H := constant_of_has_deriv_right_zero (a := s) (b := t)
      (f := fun y => F y * E y)
      (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hd x hx.1).hasDerivWithinAt) t (right_mem_Icc.mpr ht)
    rw [← hF t ht, ← hF s le_rfl] at H
    have es : E s = 1 := by simp [E]
    rw [es, mul_one] at H
    rw [Complex.exp_neg, ← div_eq_mul_inv, eq_div_iff (Complex.exp_ne_zero _)]
    exact H
  · have aux (m : ℕ) (f : Fin m → ℂ) (p : Fin (m + 1) → ℂ) (h : p 0 = 1)
        (k : ∀ i : Fin m, p i.succ = p i.castSucc * f i) :
        p (Fin.last m) = ∏ i, f i := by
      induction m with
      | zero => simpa using h
      | succ m ih =>
        rw [Fin.prod_univ_castSucc, ← Fin.succ_last, k]
        exact congrArg (· * f (Fin.last m))
          (ih (fun i => f i.castSucc) (fun i => p i.castSucc) h (fun i => k i.castSucc))
    intro m times ξ Φ h k
    exact aux m _ Φ h k
