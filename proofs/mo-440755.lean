import OMAStatements.S_mo_440755
import Mathlib

/-!
Near `1` the function `Δ` agrees with the finite Laurent sum, so its derivatives at `1` are those of
the sum. Differentiate the sum term by term twice with `hasDerivAt_zpow` and evaluate at `1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_440755.main := by
  intro r Δ a₂ hΔ h2
  rw [h2]
  have hU : ∀ᶠ t in nhds (1 : ℝ), t ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
  have hd1 : ∀ t : ℝ, t ≠ 0 → HasDerivAt
      (fun t : ℝ => ∑ p ∈ r.support, ((-1 : ℝ) ^ p.1 * r p) * t ^ p.2)
      (∑ p ∈ r.support, ((-1 : ℝ) ^ p.1 * r p) * ((p.2 : ℝ) * t ^ (p.2 - 1))) t := by
    intro t ht
    exact HasDerivAt.fun_sum fun p _ => (hasDerivAt_zpow p.2 t (Or.inl ht)).const_mul _
  have hd2 : HasDerivAt
      (fun t : ℝ => ∑ p ∈ r.support, ((-1 : ℝ) ^ p.1 * r p) * ((p.2 : ℝ) * t ^ (p.2 - 1)))
      (∑ p ∈ r.support, ((-1 : ℝ) ^ p.1 * r p) *
        ((p.2 : ℝ) * (((p.2 - 1 : ℤ) : ℝ) * (1 : ℝ) ^ (p.2 - 1 - 1)))) 1 :=
    HasDerivAt.fun_sum fun p _ =>
      ((hasDerivAt_zpow (p.2 - 1) (1 : ℝ) (Or.inl one_ne_zero)).const_mul _).const_mul _
  have e1 : Δ =ᶠ[nhds 1]
      (fun t : ℝ => ∑ p ∈ r.support, ((-1 : ℝ) ^ p.1 * r p) * t ^ p.2) :=
    hU.mono fun t ht => hΔ t ht
  have e2 : deriv Δ =ᶠ[nhds 1]
      (fun t : ℝ => ∑ p ∈ r.support, ((-1 : ℝ) ^ p.1 * r p) * ((p.2 : ℝ) * t ^ (p.2 - 1))) :=
    e1.deriv.trans (hU.mono fun t ht => (hd1 t ht).deriv)
  rw [e2.deriv_eq, hd2.deriv]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [one_zpow, mul_one, Int.cast_sub, Int.cast_one]
  ring
