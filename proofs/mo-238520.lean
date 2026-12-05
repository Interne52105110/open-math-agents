import OMAStatements.S_mo_238520
import Mathlib

/-!
Compute the two partial derivatives of the polynomial Lagrangian with `HasDerivAt`,
rewrite the inner function as `6 * deriv φ`, and use `deriv_const_mul`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_238520.main := by
  intro R k φ x hd
  have h1 : ∀ a b : ℝ, deriv (fun v => OMA.S_mo_238520.L R k a v) b = 6 * b := by
    intro a b
    have e : (fun v => OMA.S_mo_238520.L R k a v)
        = fun v => 3 * v ^ 2 + ((R / 2) * a ^ 2 - (k / 4) * a ^ 4) := by
      funext v
      simp only [OMA.S_mo_238520.L]
      ring
    rw [e]
    have := ((hasDerivAt_pow 2 b).const_mul (3 : ℝ)).add_const ((R / 2) * a ^ 2 - (k / 4) * a ^ 4)
    refine this.deriv.trans ?_
    norm_num
    ring
  have h2 : ∀ a w : ℝ, deriv (fun u => OMA.S_mo_238520.L R k u w) a = R * a - k * a ^ 3 := by
    intro a w
    have e : (fun u => OMA.S_mo_238520.L R k u w)
        = fun u => (R / 2) * u ^ 2 - (k / 4) * u ^ 4 + 3 * w ^ 2 := by
      funext u
      simp only [OMA.S_mo_238520.L]
      ring
    rw [e]
    have := (((hasDerivAt_pow 2 a).const_mul (R / 2)).sub
      ((hasDerivAt_pow 4 a).const_mul (k / 4))).add_const (3 * w ^ 2)
    refine this.deriv.trans ?_
    norm_num
    ring
  have e3 : (fun t => deriv (fun v => OMA.S_mo_238520.L R k (φ t) v) (deriv φ t))
      = fun t => 6 * deriv φ t := by
    funext t
    exact h1 _ _
  rw [e3, deriv_const_mul _ hd, h2]
  ring
