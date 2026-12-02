import OMAStatements.S_arxiv_2311_04347
import Mathlib

/-!
The gamma weight is t^(α-1) times exp(-(scale⁻¹ t)) divided by a constant. The Mellin transform
rules for division by a constant, multiplication by a power and dilation reduce it to the Mellin
transform of exp(-t), which is the Gamma integral.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_04347.main := by
  intro α scale s hα hscale hs
  have hne : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hscale.ne'
  have hw : 0 < (s + ((α : ℂ) - 1)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    linarith
  have h1 : OMA.S_arxiv_2311_04347.gammaWeight α scale = fun t : ℝ =>
      ((t : ℂ) ^ ((α : ℂ) - 1) • ((Real.exp (-(scale⁻¹ * t)) : ℝ) : ℂ)) /
        ((scale : ℂ) ^ (α : ℂ) * Complex.Gamma α) := by
    funext t
    unfold OMA.S_arxiv_2311_04347.gammaWeight
    rw [div_eq_inv_mul t scale, smul_eq_mul]
  have h2 : mellin (fun t : ℝ => ((Real.exp (-(scale⁻¹ * t)) : ℝ) : ℂ)) (s + ((α : ℂ) - 1)) =
      ((scale⁻¹ : ℝ) : ℂ) ^ (-(s + ((α : ℂ) - 1))) * Complex.Gamma (s + ((α : ℂ) - 1)) := by
    have := mellin_comp_mul_left (fun u : ℝ => ((Real.exp (-u) : ℝ) : ℂ)) (s + ((α : ℂ) - 1))
      (inv_pos.2 hscale)
    rw [this, ← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral hw, smul_eq_mul]
  have harg : (scale : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hscale.le]
    exact Real.pi_pos.ne
  have h3 : (scale : ℂ) ^ (s + ((α : ℂ) - 1)) = (scale : ℂ) ^ (s - 1) * (scale : ℂ) ^ (α : ℂ) := by
    rw [← Complex.cpow_add _ _ hne]
    ring_nf
  have hG : Complex.Gamma α ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.ofReal_re]; exact hα)
  have hP : (scale : ℂ) ^ (α : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hne)
  rw [h1, mellin_div_const, mellin_cpow_smul, h2, Complex.ofReal_inv, Complex.inv_cpow _ _ harg,
    Complex.cpow_neg, inv_inv, h3, show s + ((α : ℂ) - 1) = (α : ℂ) + s - 1 by ring]
  field_simp
