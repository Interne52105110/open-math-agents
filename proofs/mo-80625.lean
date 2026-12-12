import OMAStatements.S_mo_80625
import Mathlib

/-!
Direct computation with `HasDerivAt`. The commutator identity `H (A g) - A (H g) = A g`
holds for any `g` whose first three derivatives exist; it is checked pointwise by `ring`.
`psi0` is smooth and `A` preserves smoothness, so by induction each `A^[n] psi0` is smooth.
If `H g = c g`, then `A (H g) = c A g` and the commutator identity gives `H (A g) = (c + 1) A g`.
-/

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_80625.main := by
  have hp : ∀ y : ℝ, HasDerivAt (fun y => y ^ 2) (2 * y) y := fun y => by
    simpa using hasDerivAt_pow 2 y
  have core : ∀ g : ℝ → ℝ, Differentiable ℝ g → Differentiable ℝ (deriv g) →
      Differentiable ℝ (deriv (deriv g)) → ∀ x : ℝ,
      OMA.S_mo_80625.H (OMA.S_mo_80625.A g) x - OMA.S_mo_80625.A (OMA.S_mo_80625.H g) x =
        OMA.S_mo_80625.A g x := by
    intro g d0 d1 d2 x
    have hA' : ∀ y, HasDerivAt (OMA.S_mo_80625.A g)
        (1 / 2 * g y + y / 2 * deriv g y - deriv (deriv g) y) y := fun y =>
      (((hasDerivAt_id' y).div_const 2).mul (d0 y).hasDerivAt).sub (d1 y).hasDerivAt
    have hdA : deriv (OMA.S_mo_80625.A g) =
        fun y => 1 / 2 * g y + y / 2 * deriv g y - deriv (deriv g) y :=
      funext fun y => (hA' y).deriv
    have hdA2 : deriv (deriv (OMA.S_mo_80625.A g)) x =
        1 / 2 * deriv g x + (1 / 2 * deriv g x + x / 2 * deriv (deriv g) x) -
          deriv (deriv (deriv g)) x := by
      rw [hdA]
      exact ((((d0 x).hasDerivAt.const_mul (1 / 2)).add
        (((hasDerivAt_id' x).div_const 2).mul (d1 x).hasDerivAt)).sub (d2 x).hasDerivAt).deriv
    have hH' : HasDerivAt (OMA.S_mo_80625.H g)
        (-deriv (deriv (deriv g)) x + (2 * x / 4 * g x + x ^ 2 / 4 * deriv g x)) x :=
      ((d2 x).hasDerivAt.neg).add (((hp x).div_const 4).mul (d0 x).hasDerivAt)
    simp only [OMA.S_mo_80625.H, OMA.S_mo_80625.A]
    rw [hdA2, hH'.deriv]
    ring
  have h1 : ∀ x : ℝ, OMA.S_mo_80625.H OMA.S_mo_80625.psi0 x =
      (1 / 2) * OMA.S_mo_80625.psi0 x := by
    have hpsi : ∀ y : ℝ, HasDerivAt OMA.S_mo_80625.psi0
        (Real.exp (-y ^ 2 / 4) * (-(2 * y) / 4)) y := fun y =>
      ((hp y).neg.div_const 4).exp
    have hd1 : deriv OMA.S_mo_80625.psi0 = fun y => Real.exp (-y ^ 2 / 4) * (-(2 * y) / 4) :=
      funext fun y => (hpsi y).deriv
    intro x
    have k : HasDerivAt (fun y => Real.exp (-y ^ 2 / 4) * (-(2 * y) / 4))
        (Real.exp (-x ^ 2 / 4) * (-(2 * x) / 4) * (-(2 * x) / 4) +
          Real.exp (-x ^ 2 / 4) * (-(2 * 1) / 4)) x := (hpsi x).mul (((hasDerivAt_id' x).const_mul (2 : ℝ)).neg.div_const 4)
    simp only [OMA.S_mo_80625.H]
    rw [hd1, k.deriv]
    simp only [OMA.S_mo_80625.psi0]
    ring
  have h2 : ∀ f : ℝ → ℝ, ContDiff ℝ 3 f → ∀ x : ℝ,
      OMA.S_mo_80625.H (OMA.S_mo_80625.A f) x - OMA.S_mo_80625.A (OMA.S_mo_80625.H f) x =
        OMA.S_mo_80625.A f x := by
    intro f hf
    obtain ⟨d0, -, hf2⟩ := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (2 + 1) f from hf)
    obtain ⟨d1, -, hf1⟩ :=
      contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (deriv f) from hf2)
    obtain ⟨d2, -, -⟩ :=
      contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) (deriv (deriv f)) from hf1)
    exact core f d0 d1 d2
  have hAsm : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (OMA.S_mo_80625.A g) := fun g hg =>
    ((contDiff_id.div_const 2).mul hg).sub (contDiff_infty_iff_deriv.mp hg).2
  have hpsism : ContDiff ℝ ∞ OMA.S_mo_80625.psi0 :=
    Real.contDiff_exp.comp ((contDiff_id.pow 2).neg.div_const 4)
  have hsm : ∀ n : ℕ, ContDiff ℝ ∞ (OMA.S_mo_80625.A^[n] OMA.S_mo_80625.psi0) := by
    intro n
    induction n with
    | zero => exact hpsism
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hAsm _ ih
  have step : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → ∀ c : ℝ,
      (∀ y, OMA.S_mo_80625.H g y = c * g y) →
      ∀ x, OMA.S_mo_80625.H (OMA.S_mo_80625.A g) x = (c + 1) * OMA.S_mo_80625.A g x := by
    intro g hg c hc x
    have e := contDiff_infty_iff_deriv.mp hg
    have e' := contDiff_infty_iff_deriv.mp e.2
    have d2 := (contDiff_infty_iff_deriv.mp e'.2).1
    have k := core g e.1 e'.1 d2 x
    have hHg : OMA.S_mo_80625.H g = fun y => c * g y := funext hc
    have e2 : deriv (OMA.S_mo_80625.H g) x = c * deriv g x := by
      rw [hHg]
      exact ((e.1 x).hasDerivAt.const_mul c).deriv
    have hAH : OMA.S_mo_80625.A (OMA.S_mo_80625.H g) x = c * OMA.S_mo_80625.A g x := by
      simp only [OMA.S_mo_80625.A]
      rw [hc x, e2]
      ring
    linear_combination k + hAH
  refine ⟨h1, h2, ?_⟩
  intro n
  induction n with
  | zero =>
    intro x
    rw [Function.iterate_zero_apply, Nat.cast_zero, zero_add]
    exact h1 x
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply', Nat.cast_succ, step _ (hsm n) _ ih x]
    ring
