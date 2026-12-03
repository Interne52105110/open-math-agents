import OMAStatements.S_mo_302636
import Mathlib

/-!
Both functions are complex exponentials of affine functions, so their derivatives are explicit:
the second x-derivative is minus the function, and the t-derivative multiplies by -I resp. -I*c
with c = 1 + 2 pi / T. The initial values agree, and at t = T the exponents differ by 2 pi I.
-/

theorem OMA.solution : type_of% @OMA.S_mo_302636.main := by
  intro T hT
  have hc : ((1 + 2 * Real.pi / T : ℝ) : ℂ) = 1 + ((2 * Real.pi / T : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one]
  have hx0 : ∀ t y : ℝ, HasDerivAt (fun z : ℝ => OMA.S_mo_302636.f0 z t)
      (Complex.I * OMA.S_mo_302636.f0 y t) y := by
    intro t y
    have h1 : HasDerivAt (fun w : ℂ => Complex.exp (Complex.I * (w - (t : ℂ))))
        (Complex.exp (Complex.I * ((y : ℂ) - (t : ℂ))) * (Complex.I * 1)) (y : ℂ) :=
      (((hasDerivAt_id (y : ℂ)).sub_const (t : ℂ)).const_mul Complex.I).cexp
    simp only [OMA.S_mo_302636.f0]
    convert h1.comp_ofReal using 1
    ring
  have ht0 : ∀ x y : ℝ, HasDerivAt (fun s : ℝ => OMA.S_mo_302636.f0 x s)
      (-Complex.I * OMA.S_mo_302636.f0 x y) y := by
    intro x y
    have h1 : HasDerivAt (fun w : ℂ => Complex.exp (Complex.I * ((x : ℂ) - w)))
        (Complex.exp (Complex.I * ((x : ℂ) - (y : ℂ))) * (Complex.I * (-1))) (y : ℂ) :=
      (((hasDerivAt_id (y : ℂ)).const_sub (x : ℂ)).const_mul Complex.I).cexp
    simp only [OMA.S_mo_302636.f0]
    convert h1.comp_ofReal using 1
    ring
  have hx1 : ∀ t y : ℝ, HasDerivAt (fun z : ℝ => OMA.S_mo_302636.f1 T z t)
      (Complex.I * OMA.S_mo_302636.f1 T y t) y := by
    intro t y
    have h1 : HasDerivAt (fun w : ℂ => Complex.exp (Complex.I *
          (w - ((1 + 2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ))))
        (Complex.exp (Complex.I * ((y : ℂ) - ((1 + 2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)))
          * (Complex.I * 1)) (y : ℂ) :=
      (((hasDerivAt_id (y : ℂ)).sub_const _).const_mul Complex.I).cexp
    simp only [OMA.S_mo_302636.f1]
    convert h1.comp_ofReal using 1
    ring
  have ht1 : ∀ x y : ℝ, HasDerivAt (fun s : ℝ => OMA.S_mo_302636.f1 T x s)
      (-Complex.I * ((1 + 2 * Real.pi / T : ℝ) : ℂ) * OMA.S_mo_302636.f1 T x y) y := by
    intro x y
    have h1 : HasDerivAt (fun w : ℂ => Complex.exp (Complex.I *
          ((x : ℂ) - ((1 + 2 * Real.pi / T : ℝ) : ℂ) * w)))
        (Complex.exp (Complex.I * ((x : ℂ) - ((1 + 2 * Real.pi / T : ℝ) : ℂ) * (y : ℂ)))
          * (Complex.I * (-(((1 + 2 * Real.pi / T : ℝ) : ℂ) * 1)))) (y : ℂ) :=
      ((((hasDerivAt_id (y : ℂ)).const_mul _).const_sub (x : ℂ)).const_mul Complex.I).cexp
    simp only [OMA.S_mo_302636.f1]
    convert h1.comp_ofReal using 1
    ring
  have hd' : ((2 * Real.pi / T : ℝ) : ℂ) * (T : ℂ) = 2 * (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hT.ne', Complex.ofReal_mul, Complex.ofReal_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x t
    have hd : (fun y : ℝ => deriv (fun z : ℝ => OMA.S_mo_302636.f0 z t) y)
        = fun y => Complex.I * OMA.S_mo_302636.f0 y t := by
      funext y
      exact (hx0 t y).deriv
    rw [hd, ((hx0 t x).const_mul Complex.I).deriv, (ht0 x t).deriv]
    simp only [OMA.S_mo_302636.g0, Complex.ofReal_zero, zero_mul, add_zero]
    ring
  · intro x t
    have hd : (fun y : ℝ => deriv (fun z : ℝ => OMA.S_mo_302636.f1 T z t) y)
        = fun y => Complex.I * OMA.S_mo_302636.f1 T y t := by
      funext y
      exact (hx1 t y).deriv
    rw [hd, ((hx1 t x).const_mul Complex.I).deriv, (ht1 x t).deriv]
    simp only [OMA.S_mo_302636.g1]
    rw [hc]
    linear_combination (((2 * Real.pi / T : ℝ) : ℂ) * OMA.S_mo_302636.f1 T x t) * Complex.I_mul_I
  · intro x
    simp [OMA.S_mo_302636.f0, OMA.S_mo_302636.f1]
  · intro x
    have he : Complex.I * ((x : ℂ) - (T : ℂ))
        = Complex.I * ((x : ℂ) - ((1 + 2 * Real.pi / T : ℝ) : ℂ) * (T : ℂ))
          + 2 * (Real.pi : ℂ) * Complex.I := by
      rw [hc]
      linear_combination Complex.I * hd'
    simp only [OMA.S_mo_302636.f0, OMA.S_mo_302636.f1]
    rw [he, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · intro h
    have h0 := congrFun h 0
    simp only [OMA.S_mo_302636.g0, OMA.S_mo_302636.g1] at h0
    have hp : 0 < 2 * Real.pi / T := by positivity
    linarith
