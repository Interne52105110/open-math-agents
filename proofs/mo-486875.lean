import OMAStatements.S_mo_486875
import Mathlib

/-!
With `v = exp ∘ u` one has `v' = v * u'` and `v'' = v * u' * u' + v * u''`, hence
`v * v'' - v' ^ 2 = v ^ 2 * u''`. For an affine `u` the second derivative vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_486875.main := by
  have key : ∀ u : ℝ → ℝ, Differentiable ℝ u → Differentiable ℝ (deriv u) → ∀ x : ℝ,
      Real.exp (u x) * deriv (deriv (fun t => Real.exp (u t))) x -
          deriv (fun t => Real.exp (u t)) x ^ 2 =
        Real.exp (u x) ^ 2 * deriv (deriv u) x := by
    intro u hu hu' x
    have h1 : deriv (fun t => Real.exp (u t)) = fun t => Real.exp (u t) * deriv u t := by
      funext t
      exact ((Real.hasDerivAt_exp (u t)).comp t (hu t).hasDerivAt).deriv
    have h2 : deriv (fun t => Real.exp (u t) * deriv u t) x =
        Real.exp (u x) * deriv u x * deriv u x + Real.exp (u x) * deriv (deriv u) x := by
      have hd : HasDerivAt (fun t => Real.exp (u t)) (Real.exp (u x) * deriv u x) x :=
        (Real.hasDerivAt_exp (u x)).comp x (hu x).hasDerivAt
      exact (hd.mul (hu' x).hasDerivAt).deriv
    simp only [h1, h2]
    ring
  refine ⟨key, ?_⟩
  intro c₀ c₁ x
  have hu : Differentiable ℝ (fun t : ℝ => c₁ * t + c₀) := by fun_prop
  have hd : deriv (fun t : ℝ => c₁ * t + c₀) = fun _ => c₁ := by
    funext t
    simp
  have hu' : Differentiable ℝ (deriv (fun t : ℝ => c₁ * t + c₀)) := by
    rw [hd]
    exact differentiable_const c₁
  have h := key (fun t => c₁ * t + c₀) hu hu' x
  rw [hd, deriv_const, mul_zero] at h
  exact h
