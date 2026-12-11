import OMAStatements.S_mo_237077
import Mathlib

/-!
Every function used depends only on the first row `(a, b)` of the matrix, and the three flows act
on the first row by `(a e^t, b e^-t)`, `(a, a t + b)`, `(a + b t, b)`.  So each left-invariant
field is computed by a chain-rule lemma along a curve `(α t, β t)`.
(a) `f = 1/(a^2+b^2)`: the Casimir vanishes identically, the Laplacian is `2` at the identity.
(b) `f = a b`: the Laplacian vanishes identically, the Casimir is `4 a b`, nonzero at `exp(E)`.
-/

open OMA.S_mo_237077 in
open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_237077.main := by
  have hmul0 : ∀ g h : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (g * h) 0 0 = g 0 0 * h 0 0 + g 0 1 * h 1 0 := by
    intro g h
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hmul1 : ∀ g h : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (g * h) 0 1 = g 0 0 * h 0 1 + g 0 1 * h 1 1 := by
    intro g h
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hH0 : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ),
      (g * expH t) 0 0 = g 0 0 * Real.exp t := by
    intro g t
    rw [hmul0]
    show g 0 0 * Real.exp t + g 0 1 * 0 = _
    rw [mul_zero, add_zero]
  have hH1 : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ),
      (g * expH t) 0 1 = g 0 1 * Real.exp (-t) := by
    intro g t
    rw [hmul1]
    show g 0 0 * 0 + g 0 1 * Real.exp (-t) = _
    rw [mul_zero, zero_add]
  have hE0 : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ),
      (g * expE t) 0 0 = g 0 0 := by
    intro g t
    rw [hmul0]
    show g 0 0 * 1 + g 0 1 * 0 = _
    rw [mul_one, mul_zero, add_zero]
  have hE1 : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ),
      (g * expE t) 0 1 = g 0 0 * t + g 0 1 := by
    intro g t
    rw [hmul1]
    show g 0 0 * t + g 0 1 * 1 = _
    rw [mul_one]
  have hF0 : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ),
      (g * expF t) 0 0 = g 0 0 + g 0 1 * t := by
    intro g t
    rw [hmul0]
    show g 0 0 * 1 + g 0 1 * t = _
    rw [mul_one]
  have hF1 : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ),
      (g * expF t) 0 1 = g 0 1 := by
    intro g t
    rw [hmul1]
    show g 0 0 * 0 + g 0 1 * 1 = _
    rw [mul_zero, zero_add, mul_one]
  have hrow : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, g 0 0 ^ 2 + g 0 1 ^ 2 ≠ 0 := by
    intro g h
    have hd := g.det_coe
    rw [Matrix.det_fin_two] at hd
    have ha2 : g 0 0 ^ 2 = 0 := by linarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1)]
    have hb2 : g 0 1 ^ 2 = 0 := by linarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1)]
    have ha : g 0 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp ha2
    have hb : g 0 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp hb2
    rw [ha, hb] at hd
    norm_num at hd
  -- the three chain-rule lemmas
  have LH : ∀ (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℝ → ℝ),
      (∀ (α β : ℝ → ℝ) (α' β' : ℝ), HasDerivAt α α' 0 → HasDerivAt β β' 0 →
        α 0 ^ 2 + β 0 ^ 2 ≠ 0 → HasDerivAt (fun t => φ (α t) (β t)) (ψ (α 0) (β 0) α' β') 0) →
      lie expH (fun h => φ (h 0 0) (h 0 1)) = fun h => ψ (h 0 0) (h 0 1) (h 0 0) (-(h 0 1)) := by
    intro φ ψ hd
    funext g
    have hα : HasDerivAt (fun t : ℝ => g 0 0 * Real.exp t) (g 0 0) 0 := by
      have h := (Real.hasDerivAt_exp 0).const_mul (g 0 0)
      rw [Real.exp_zero, mul_one] at h
      exact h
    have hβ : HasDerivAt (fun t : ℝ => g 0 1 * Real.exp (-t)) (-(g 0 1)) 0 := by
      have h : HasDerivAt (fun t : ℝ => g 0 1 * Real.exp (-t))
          (g 0 1 * (Real.exp (-0) * -1)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).neg.exp).const_mul (g 0 1)
      have e : g 0 1 * (Real.exp (-0) * -1) = -(g 0 1) := by
        rw [neg_zero, Real.exp_zero]
        ring
      rw [e] at h
      exact h
    have key := hd _ _ _ _ hα hβ (by
      show (g 0 0 * Real.exp 0) ^ 2 + (g 0 1 * Real.exp (-0)) ^ 2 ≠ 0
      rw [neg_zero, Real.exp_zero, mul_one, mul_one]
      exact hrow g)
    simp only [neg_zero, Real.exp_zero, mul_one] at key
    have e : (fun t => φ ((g * expH t) 0 0) ((g * expH t) 0 1)) =
        fun t => φ (g 0 0 * Real.exp t) (g 0 1 * Real.exp (-t)) := by
      funext t
      rw [hH0, hH1]
    show deriv (fun t => φ ((g * expH t) 0 0) ((g * expH t) 0 1)) 0 = _
    rw [e]
    exact key.deriv
  have LE : ∀ (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℝ → ℝ),
      (∀ (α β : ℝ → ℝ) (α' β' : ℝ), HasDerivAt α α' 0 → HasDerivAt β β' 0 →
        α 0 ^ 2 + β 0 ^ 2 ≠ 0 → HasDerivAt (fun t => φ (α t) (β t)) (ψ (α 0) (β 0) α' β') 0) →
      lie expE (fun h => φ (h 0 0) (h 0 1)) = fun h => ψ (h 0 0) (h 0 1) 0 (h 0 0) := by
    intro φ ψ hd
    funext g
    have hα : HasDerivAt (fun _ : ℝ => g 0 0) 0 0 := hasDerivAt_const 0 (g 0 0)
    have hβ : HasDerivAt (fun t : ℝ => g 0 0 * t + g 0 1) (g 0 0) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul (g 0 0)).add_const (g 0 1)
      rw [mul_one] at h
      exact h
    have key := hd _ _ _ _ hα hβ (by
      show g 0 0 ^ 2 + (g 0 0 * 0 + g 0 1) ^ 2 ≠ 0
      rw [mul_zero, zero_add]
      exact hrow g)
    simp only [mul_zero, zero_add] at key
    have e : (fun t => φ ((g * expE t) 0 0) ((g * expE t) 0 1)) =
        fun t => φ (g 0 0) (g 0 0 * t + g 0 1) := by
      funext t
      rw [hE0, hE1]
    show deriv (fun t => φ ((g * expE t) 0 0) ((g * expE t) 0 1)) 0 = _
    rw [e]
    exact key.deriv
  have LF : ∀ (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℝ → ℝ),
      (∀ (α β : ℝ → ℝ) (α' β' : ℝ), HasDerivAt α α' 0 → HasDerivAt β β' 0 →
        α 0 ^ 2 + β 0 ^ 2 ≠ 0 → HasDerivAt (fun t => φ (α t) (β t)) (ψ (α 0) (β 0) α' β') 0) →
      lie expF (fun h => φ (h 0 0) (h 0 1)) = fun h => ψ (h 0 0) (h 0 1) (h 0 1) 0 := by
    intro φ ψ hd
    funext g
    have hα : HasDerivAt (fun t : ℝ => g 0 0 + g 0 1 * t) (g 0 1) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul (g 0 1)).const_add (g 0 0)
      rw [mul_one] at h
      exact h
    have hβ : HasDerivAt (fun _ : ℝ => g 0 1) 0 0 := hasDerivAt_const 0 (g 0 1)
    have key := hd _ _ _ _ hα hβ (by
      show (g 0 0 + g 0 1 * 0) ^ 2 + g 0 1 ^ 2 ≠ 0
      rw [mul_zero, add_zero]
      exact hrow g)
    simp only [mul_zero, add_zero] at key
    have e : (fun t => φ ((g * expF t) 0 0) ((g * expF t) 0 1)) =
        fun t => φ (g 0 0 + g 0 1 * t) (g 0 1) := by
      funext t
      rw [hF0, hF1]
    show deriv (fun t => φ ((g * expF t) 0 0) ((g * expF t) 0 1)) 0 = _
    rw [e]
    exact key.deriv
  -- derivative computations along a general curve
  have K0 : ∀ (α β : ℝ → ℝ) (α' β' : ℝ), HasDerivAt α α' 0 → HasDerivAt β β' 0 →
      α 0 ^ 2 + β 0 ^ 2 ≠ 0 →
      HasDerivAt (fun t => (α t ^ 2 + β t ^ 2)⁻¹)
        (-(2 * α 0 * α' + 2 * β 0 * β') / (α 0 ^ 2 + β 0 ^ 2) ^ 2) 0 := by
    intro α β α' β' hα hβ hne
    have hu : HasDerivAt (fun t => α t * α t + β t * β t)
        (α' * α 0 + α 0 * α' + (β' * β 0 + β 0 * β')) 0 := (hα.mul hα).add (hβ.mul hβ)
    have hne' : α 0 * α 0 + β 0 * β 0 ≠ 0 := by
      rw [← sq, ← sq]
      exact hne
    have hi : HasDerivAt (fun t => (α t * α t + β t * β t)⁻¹)
        (-(α' * α 0 + α 0 * α' + (β' * β 0 + β 0 * β')) / (α 0 * α 0 + β 0 * β 0) ^ 2) 0 :=
      hu.inv hne'
    have e1 : (fun t => (α t ^ 2 + β t ^ 2)⁻¹) = fun t => (α t * α t + β t * β t)⁻¹ := by
      funext t
      rw [sq, sq]
    have e2 : -(2 * α 0 * α' + 2 * β 0 * β') / (α 0 ^ 2 + β 0 ^ 2) ^ 2 =
        -(α' * α 0 + α 0 * α' + (β' * β 0 + β 0 * β')) / (α 0 * α 0 + β 0 * β 0) ^ 2 := by
      ring
    rw [e1, e2]
    exact hi
  have K1 : ∀ (ν α β : ℝ → ℝ) (ν' α' β' : ℝ), HasDerivAt ν ν' 0 → HasDerivAt α α' 0 →
      HasDerivAt β β' 0 → α 0 ^ 2 + β 0 ^ 2 ≠ 0 →
      HasDerivAt (fun t => ν t / (α t ^ 2 + β t ^ 2) ^ 2)
        ((ν' * (α 0 ^ 2 + β 0 ^ 2) - ν 0 * (2 * (2 * α 0 * α' + 2 * β 0 * β'))) /
          (α 0 ^ 2 + β 0 ^ 2) ^ 3) 0 := by
    intro ν α β ν' α' β' hν hα hβ hne
    have hu : HasDerivAt (fun t => α t * α t + β t * β t)
        (α' * α 0 + α 0 * α' + (β' * β 0 + β 0 * β')) 0 := (hα.mul hα).add (hβ.mul hβ)
    have hne' : α 0 * α 0 + β 0 * β 0 ≠ 0 := by
      rw [← sq, ← sq]
      exact hne
    have hu2 : HasDerivAt (fun t => (α t * α t + β t * β t) * (α t * α t + β t * β t))
        ((α' * α 0 + α 0 * α' + (β' * β 0 + β 0 * β')) * (α 0 * α 0 + β 0 * β 0) +
          (α 0 * α 0 + β 0 * β 0) * (α' * α 0 + α 0 * α' + (β' * β 0 + β 0 * β'))) 0 :=
      hu.mul hu
    have hd : HasDerivAt
        (fun t => ν t / ((α t * α t + β t * β t) * (α t * α t + β t * β t)))
        ((ν' * ((α 0 * α 0 + β 0 * β 0) * (α 0 * α 0 + β 0 * β 0)) -
          ν 0 * ((α' * α 0 + α 0 * α' + (β' * β 0 + β 0 * β')) * (α 0 * α 0 + β 0 * β 0) +
            (α 0 * α 0 + β 0 * β 0) * (α' * α 0 + α 0 * α' + (β' * β 0 + β 0 * β')))) /
          ((α 0 * α 0 + β 0 * β 0) * (α 0 * α 0 + β 0 * β 0)) ^ 2) 0 :=
      hν.div hu2 (mul_ne_zero hne' hne')
    have e1 : (fun t => ν t / (α t ^ 2 + β t ^ 2) ^ 2) =
        fun t => ν t / ((α t * α t + β t * β t) * (α t * α t + β t * β t)) := by
      funext t
      ring
    have e2 : (ν' * (α 0 ^ 2 + β 0 ^ 2) - ν 0 * (2 * (2 * α 0 * α' + 2 * β 0 * β'))) /
          (α 0 ^ 2 + β 0 ^ 2) ^ 3 =
        (ν' * ((α 0 * α 0 + β 0 * β 0) * (α 0 * α 0 + β 0 * β 0)) -
          ν 0 * ((α' * α 0 + α 0 * α' + (β' * β 0 + β 0 * β')) * (α 0 * α 0 + β 0 * β 0) +
            (α 0 * α 0 + β 0 * β 0) * (α' * α 0 + α 0 * α' + (β' * β 0 + β 0 * β')))) /
          ((α 0 * α 0 + β 0 * β 0) * (α 0 * α 0 + β 0 * β 0)) ^ 2 := by
      rw [div_eq_div_iff (pow_ne_zero 3 hne) (pow_ne_zero 2 (mul_ne_zero hne' hne'))]
      ring
    rw [e1, e2]
    exact hd
  have KQ : ∀ (α β : ℝ → ℝ) (α' β' : ℝ), HasDerivAt α α' 0 → HasDerivAt β β' 0 →
      α 0 ^ 2 + β 0 ^ 2 ≠ 0 →
      HasDerivAt (fun t => (-2 * (α t * β t)) / (α t ^ 2 + β t ^ 2) ^ 2)
        ((-2 * (α' * β 0 + α 0 * β') * (α 0 ^ 2 + β 0 ^ 2) -
          -2 * (α 0 * β 0) * (2 * (2 * α 0 * α' + 2 * β 0 * β'))) /
          (α 0 ^ 2 + β 0 ^ 2) ^ 3) 0 := by
    intro α β α' β' hα hβ hne
    exact K1 (fun t => -2 * (α t * β t)) α β _ α' β' ((hα.mul hβ).const_mul (-2)) hα hβ hne
  have KP : ∀ (α β : ℝ → ℝ) (α' β' : ℝ), HasDerivAt α α' 0 → HasDerivAt β β' 0 →
      α 0 ^ 2 + β 0 ^ 2 ≠ 0 →
      HasDerivAt (fun t => (-2 * (α t * α t - β t * β t)) / (α t ^ 2 + β t ^ 2) ^ 2)
        ((-2 * (α' * α 0 + α 0 * α' - (β' * β 0 + β 0 * β')) * (α 0 ^ 2 + β 0 ^ 2) -
          -2 * (α 0 * α 0 - β 0 * β 0) * (2 * (2 * α 0 * α' + 2 * β 0 * β'))) /
          (α 0 ^ 2 + β 0 ^ 2) ^ 3) 0 := by
    intro α β α' β' hα hβ hne
    exact K1 (fun t => -2 * (α t * α t - β t * β t)) α β _ α' β'
      (((hα.mul hα).sub (hβ.mul hβ)).const_mul (-2)) hα hβ hne
  refine ⟨?_, ?_⟩
  · -- (a) f = 1 / (a^2 + b^2)
    have A1 : lie expH (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
          (h 0 0 ^ 2 + h 0 1 ^ 2)⁻¹) =
        fun h => (-2 * (h 0 0 * h 0 0 - h 0 1 * h 0 1)) / (h 0 0 ^ 2 + h 0 1 ^ 2) ^ 2 :=
      (LH (fun a b => (a ^ 2 + b ^ 2)⁻¹)
        (fun a b α' β' => -(2 * a * α' + 2 * b * β') / (a ^ 2 + b ^ 2) ^ 2) K0).trans
        (funext fun h => by ring)
    have A2 : lie expE (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
          (h 0 0 ^ 2 + h 0 1 ^ 2)⁻¹) =
        fun h => (-2 * (h 0 0 * h 0 1)) / (h 0 0 ^ 2 + h 0 1 ^ 2) ^ 2 :=
      (LE (fun a b => (a ^ 2 + b ^ 2)⁻¹)
        (fun a b α' β' => -(2 * a * α' + 2 * b * β') / (a ^ 2 + b ^ 2) ^ 2) K0).trans
        (funext fun h => by ring)
    have A3 : lie expF (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
          (h 0 0 ^ 2 + h 0 1 ^ 2)⁻¹) =
        fun h => (-2 * (h 0 0 * h 0 1)) / (h 0 0 ^ 2 + h 0 1 ^ 2) ^ 2 :=
      (LF (fun a b => (a ^ 2 + b ^ 2)⁻¹)
        (fun a b α' β' => -(2 * a * α' + 2 * b * β') / (a ^ 2 + b ^ 2) ^ 2) K0).trans
        (funext fun h => by ring)
    have B1 := LH (fun a b => (-2 * (a * a - b * b)) / (a ^ 2 + b ^ 2) ^ 2)
      (fun a b α' β' => (-2 * (α' * a + a * α' - (β' * b + b * β')) * (a ^ 2 + b ^ 2) -
          -2 * (a * a - b * b) * (2 * (2 * a * α' + 2 * b * β'))) / (a ^ 2 + b ^ 2) ^ 3) KP
    have B2 := LE (fun a b => (-2 * (a * b)) / (a ^ 2 + b ^ 2) ^ 2)
      (fun a b α' β' => (-2 * (α' * b + a * β') * (a ^ 2 + b ^ 2) -
          -2 * (a * b) * (2 * (2 * a * α' + 2 * b * β'))) / (a ^ 2 + b ^ 2) ^ 3) KQ
    have B3 := LF (fun a b => (-2 * (a * b)) / (a ^ 2 + b ^ 2) ^ 2)
      (fun a b α' β' => (-2 * (α' * b + a * β') * (a ^ 2 + b ^ 2) -
          -2 * (a * b) * (2 * (2 * a * α' + 2 * b * β'))) / (a ^ 2 + b ^ 2) ^ 3) KQ
    refine ⟨fun m => (m 0 0 ^ 2 + m 0 1 ^ 2)⁻¹, ?_, ?_, ?_⟩
    · exact (by fun_prop : ContDiff ℝ ∞
        (fun m : Fin 2 → Fin 2 → ℝ => m 0 0 ^ 2 + m 0 1 ^ 2)).contDiffOn.inv (fun m hm => hm)
    · intro g
      show (1 / 2) * lie expH (lie expH (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
            (h 0 0 ^ 2 + h 0 1 ^ 2)⁻¹)) g +
          lie expE (lie expF (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
            (h 0 0 ^ 2 + h 0 1 ^ 2)⁻¹)) g +
          lie expF (lie expE (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
            (h 0 0 ^ 2 + h 0 1 ^ 2)⁻¹)) g = 0
      simp only [A1, A2, A3, B1, B2, B3]
      rw [mul_div_assoc', ← add_div, ← add_div, div_eq_zero_iff]
      left
      ring
    · refine ⟨1, ?_⟩
      show lie expH (lie expH (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
            (h 0 0 ^ 2 + h 0 1 ^ 2)⁻¹)) 1 +
          lie expE (lie expE (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
            (h 0 0 ^ 2 + h 0 1 ^ 2)⁻¹)) 1 +
          lie expF (lie expF (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
            (h 0 0 ^ 2 + h 0 1 ^ 2)⁻¹)) 1 ≠ 0
      have e00 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 0 0 = 1 := rfl
      have e01 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 0 1 = 0 := rfl
      simp only [A1, A2, A3, B1, B2, B3]
      rw [e00, e01]
      norm_num
  · -- (b) f = a * b
    have KM : ∀ (α β : ℝ → ℝ) (α' β' : ℝ), HasDerivAt α α' 0 → HasDerivAt β β' 0 →
        α 0 ^ 2 + β 0 ^ 2 ≠ 0 →
        HasDerivAt (fun t => α t * β t) (α' * β 0 + α 0 * β') 0 :=
      fun α β α' β' hα hβ _ => hα.mul hβ
    have KA : ∀ (α β : ℝ → ℝ) (α' β' : ℝ), HasDerivAt α α' 0 → HasDerivAt β β' 0 →
        α 0 ^ 2 + β 0 ^ 2 ≠ 0 →
        HasDerivAt (fun t => α t * α t) (α' * α 0 + α 0 * α') 0 :=
      fun α β α' β' hα _ _ => hα.mul hα
    have KB : ∀ (α β : ℝ → ℝ) (α' β' : ℝ), HasDerivAt α α' 0 → HasDerivAt β β' 0 →
        α 0 ^ 2 + β 0 ^ 2 ≠ 0 →
        HasDerivAt (fun t => β t * β t) (β' * β 0 + β 0 * β') 0 :=
      fun α β α' β' _ hβ _ => hβ.mul hβ
    have KZ : ∀ (α β : ℝ → ℝ) (α' β' : ℝ), HasDerivAt α α' 0 → HasDerivAt β β' 0 →
        α 0 ^ 2 + β 0 ^ 2 ≠ 0 →
        HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 :=
      fun α β α' β' _ _ _ => hasDerivAt_const 0 0
    have A1 : lie expH (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ => h 0 0 * h 0 1) =
        fun _ => 0 :=
      (LH (fun a b => a * b) (fun a b α' β' => α' * b + a * β') KM).trans
        (funext fun h => by ring)
    have A2 : lie expE (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ => h 0 0 * h 0 1) =
        fun h => h 0 0 * h 0 0 :=
      (LE (fun a b => a * b) (fun a b α' β' => α' * b + a * β') KM).trans
        (funext fun h => by ring)
    have A3 : lie expF (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ => h 0 0 * h 0 1) =
        fun h => h 0 1 * h 0 1 :=
      (LF (fun a b => a * b) (fun a b α' β' => α' * b + a * β') KM).trans
        (funext fun h => by ring)
    have B1 := LH (fun _ _ => 0) (fun _ _ _ _ => 0) KZ
    have B2 := LE (fun a _ => a * a) (fun a _ α' _ => α' * a + a * α') KA
    have B3 := LF (fun _ b => b * b) (fun _ b _ β' => β' * b + b * β') KB
    have B4 := LE (fun _ b => b * b) (fun _ b _ β' => β' * b + b * β') KB
    have B5 := LF (fun a _ => a * a) (fun a _ α' _ => α' * a + a * α') KA
    refine ⟨fun m => m 0 0 * m 0 1, by fun_prop, ?_, ?_⟩
    · intro g
      show lie expH (lie expH (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
            h 0 0 * h 0 1)) g +
          lie expE (lie expE (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
            h 0 0 * h 0 1)) g +
          lie expF (lie expF (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
            h 0 0 * h 0 1)) g = 0
      simp only [A1, A2, A3, B1, B2, B3]
      ring
    · refine ⟨expE 1, ?_⟩
      show (1 / 2) * lie expH (lie expH (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
            h 0 0 * h 0 1)) (expE 1) +
          lie expE (lie expF (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
            h 0 0 * h 0 1)) (expE 1) +
          lie expF (lie expE (fun h : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
            h 0 0 * h 0 1)) (expE 1) ≠ 0
      have e00 : (expE 1) 0 0 = 1 := rfl
      have e01 : (expE 1) 0 1 = 1 := rfl
      simp only [A1, A2, A3, B1, B4, B5]
      rw [e00, e01]
      norm_num
