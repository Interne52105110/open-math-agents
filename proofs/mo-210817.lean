import OMAStatements.S_mo_210817
import Mathlib

/-!
The chirp is a unimodular continuous function. For y in [1,2] the product
exp(-ixy) chirp(x+y) test(y) equals exp(ix²/2), and it vanishes elsewhere, so the transform
at x is exp(ix²/2) times the length of [1,2], of norm 1. The weighted test function is a
continuous function on a compact interval, hence integrable. Finally the function
|x|^(βq) is not integrable on the positive half-line for any exponent.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_210817.main := by
  intro p q b hp _ hb _ β _
  have hE1 : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) ^ 2 / 2)‖ = 1 := by
    intro t
    have h : Complex.I * (t : ℂ) ^ 2 / 2 = ((t ^ 2 / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hE2 : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ) ^ 2 / 2)‖ = 1 := by
    intro t
    have h : -Complex.I * (t : ℂ) ^ 2 / 2 = ((-(t ^ 2 / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hin : ∀ y ∈ Set.Icc (1 : ℝ) 2, ‖OMA.S_mo_210817.test y‖ = 1 := by
    intro y hy
    show ‖(Set.Icc (1 : ℝ) 2).indicator
      (fun y : ℝ => Complex.exp (-Complex.I * (y : ℂ) ^ 2 / 2)) y‖ = 1
    rw [Set.indicator_of_mem hy]
    exact hE2 y
  have hout : ∀ y, y ∉ Set.Icc (1 : ℝ) 2 → OMA.S_mo_210817.test y = 0 := by
    intro y hy
    show (Set.Icc (1 : ℝ) 2).indicator
      (fun y : ℝ => Complex.exp (-Complex.I * (y : ℂ) ^ 2 / 2)) y = 0
    rw [Set.indicator_of_notMem hy]
  have hpt : ∀ x : ℝ, (fun y : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) *
      OMA.S_mo_210817.chirp (x + y) * OMA.S_mo_210817.test y) =
      (Set.Icc (1 : ℝ) 2).indicator (fun _ : ℝ => Complex.exp (Complex.I * (x : ℂ) ^ 2 / 2)) := by
    intro x
    funext y
    by_cases hy : y ∈ Set.Icc (1 : ℝ) 2
    · rw [Set.indicator_of_mem hy]
      show Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) *
        Complex.exp (Complex.I * ((x + y : ℝ) : ℂ) ^ 2 / 2) *
        (Set.Icc (1 : ℝ) 2).indicator
          (fun y : ℝ => Complex.exp (-Complex.I * (y : ℂ) ^ 2 / 2)) y = _
      rw [Set.indicator_of_mem hy, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · rw [Set.indicator_of_notMem hy, hout y hy, mul_zero]
  have h5 : ∀ x : ℝ, ‖OMA.S_mo_210817.transform OMA.S_mo_210817.chirp
      OMA.S_mo_210817.test x‖ = 1 := by
    intro x
    rw [OMA.S_mo_210817.transform, hpt x, integral_indicator measurableSet_Icc,
      setIntegral_const, norm_smul, hE1 x, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  refine ⟨⟨?_, hE1⟩, ?_, ?_, ?_, h5, ?_⟩
  · show Continuous fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) ^ 2 / 2)
    fun_prop
  · have hm : Measurable fun y : ℝ => Complex.exp (-Complex.I * (y : ℂ) ^ 2 / 2) :=
      Continuous.measurable (by fun_prop)
    exact hm.indicator measurableSet_Icc
  · have heq : (fun y : ℝ => ‖OMA.S_mo_210817.test y‖ ^ p * |y| ^ (b * p)) =
        (Set.Icc (1 : ℝ) 2).indicator (fun y : ℝ => |y| ^ (b * p)) := by
      funext y
      by_cases hy : y ∈ Set.Icc (1 : ℝ) 2
      · rw [Set.indicator_of_mem hy, hin y hy, Real.one_rpow, one_mul]
      · have hp0 : p ≠ 0 := by linarith
        rw [Set.indicator_of_notMem hy, hout y hy, norm_zero, Real.zero_rpow hp0, zero_mul]
    have hbp : 0 ≤ b * p := (mul_pos hb (by linarith)).le
    have hcont : Continuous fun y : ℝ => |y| ^ (b * p) :=
      continuous_abs.rpow_const (fun _ => Or.inr hbp)
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  · intro x
    rw [hpt x, integrable_indicator_iff measurableSet_Icc]
    exact continuousOn_const.integrableOn_compact isCompact_Icc
  · intro hI
    have h1 : IntegrableOn (fun x : ℝ => x ^ (β * q)) (Set.Ioi 0) := by
      refine (hI.integrableOn (s := Set.Ioi 0)).congr_fun ?_ measurableSet_Ioi
      intro x hx
      show ‖OMA.S_mo_210817.transform OMA.S_mo_210817.chirp OMA.S_mo_210817.test x‖ ^ q *
        |x| ^ (β * q) = x ^ (β * q)
      rw [h5 x, Real.one_rpow, one_mul, abs_of_pos hx]
    exact not_integrableOn_Ioi_rpow _ h1
