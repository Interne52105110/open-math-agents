import OMAStatements.S_mo_69641
import Mathlib

/-!
Parseval on the circle of period 2 pi: the inner product of conj G and wave x, where
G t = exp (-y cos 2t), is the sum over i of (coefficient of G at -i) times I_i(x).
By the shift t -> t + pi the odd coefficients vanish, and the substitution s = pi - 2t
identifies the coefficient at -2k with (-1)^k I_k(y).
-/

open MeasureTheory in
open scoped Real in
theorem OMA.solution : type_of% @OMA.S_mo_69641.main := by
  intro x y
  have hT : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hE : ∀ (n : ℤ) (t : ℝ),
      fourier n (t : AddCircle (2 * π)) = Complex.exp (n * t * Complex.I) := by
    intro n t
    rw [fourier_coe_apply]
    congr 1
    have h2 : (2 : ℂ) * (π : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast
    rw [div_eq_iff h2]
    ring
  have hadd : ∀ (n : ℤ) (a b : AddCircle (2 * π)),
      fourier n (a + b) = fourier n a * fourier n b := by
    intro n a b
    simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  have hpi : ∀ n : ℤ, fourier n ((π : ℝ) : AddCircle (2 * π)) = (-1 : ℂ) ^ n := by
    intro n
    rw [hE, mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hI : ∀ f : AddCircle (2 * π) → ℂ,
      ∫ t, f t ∂AddCircle.haarAddCircle = (2 * π)⁻¹ • ∫ t in (0 : ℝ)..2 * π, f t := by
    intro f
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) 0 f,
      zero_add]
  have hwc : ∀ z : ℂ, Continuous (OMA.S_mo_69641.wave z) := fun z =>
    Complex.continuous_exp.comp (continuous_const.mul
      ((fourier (T := 2 * π) 1).continuous.add (fourier (T := 2 * π) (-1)).continuous))
  obtain ⟨G, hG⟩ : ∃ G : C(AddCircle (2 * π), ℂ),
      ∀ t, G t = Complex.exp (-y / 2 * (fourier 2 t + fourier (-2) t)) :=
    ⟨⟨fun t => Complex.exp (-y / 2 * (fourier 2 t + fourier (-2) t)),
      Complex.continuous_exp.comp (continuous_const.mul
        ((fourier (T := 2 * π) 2).continuous.add (fourier (T := 2 * π) (-2)).continuous))⟩,
      fun _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : C(AddCircle (2 * π), ℂ), ∀ t, V t = OMA.S_mo_69641.wave x t :=
    ⟨⟨_, hwc x⟩, fun _ => rfl⟩
  have hVf : ⇑V = OMA.S_mo_69641.wave x := funext hV
  have hodd : ∀ k : ℤ, ∫ t, fourier (2 * k + 1) t * G t ∂AddCircle.haarAddCircle = 0 := by
    intro k
    apply integral_eq_zero_of_add_right_eq_neg (g := ((π : ℝ) : AddCircle (2 * π)))
    intro t
    rw [hG, hG, hadd, hadd, hadd, hpi, hpi, hpi, (odd_two_mul_add_one k).neg_one_zpow,
      even_two.neg_one_zpow, (even_neg.mpr even_two).neg_one_zpow]
    simp only [mul_one]
    ring
  have heven : ∀ k : ℤ, ∫ t, fourier (2 * k) t * G t ∂AddCircle.haarAddCircle =
      (-1 : ℂ) ^ k * OMA.S_mo_69641.besselI k y := by
    intro k
    obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℂ,
        F = fun s : ℝ => fourier (-k) (s : AddCircle (2 * π)) •
          OMA.S_mo_69641.wave y (s : AddCircle (2 * π)) :=
      ⟨_, rfl⟩
    have hFc : Continuous F := by
      rw [hFdef]
      exact ((fourier (T := 2 * π) (-k)).continuous.comp (AddCircle.continuous_mk' _)).smul
        ((hwc y).comp (AddCircle.continuous_mk' _))
    have hFper : Function.Periodic F (2 * π) := by
      intro s
      rw [hFdef]
      simp only [AddCircle.coe_add_period]
    have hint : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b =>
      hFc.intervalIntegrable a b
    have hper2 : ∫ s in (π - 2 * (2 * π))..(π - 2 * 0), F s =
        2 * ∫ s in (0 : ℝ)..2 * π, F s := by
      have h1 := hFper.intervalIntegral_add_eq_add (π - 2 * (2 * π))
        (π - 2 * (2 * π) + 2 * π) hint
      have h2 := hFper.intervalIntegral_add_eq (π - 2 * (2 * π)) 0
      rw [zero_add] at h2
      rw [show π - 2 * 0 = π - 2 * (2 * π) + 2 * π + 2 * π by ring, h1, h2]
      ring
    have hk : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (-k) = 1 := by
      rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero k (by norm_num))]
    have hpt : ∀ t : ℝ, fourier (2 * k) (t : AddCircle (2 * π)) * G t =
        (-1 : ℂ) ^ k * F (π - 2 * t) := by
      intro t
      rw [hFdef, hG]
      simp only [OMA.S_mo_69641.wave, smul_eq_mul]
      rw [show ((π - 2 * t : ℝ) : AddCircle (2 * π)) =
          ((π : ℝ) : AddCircle (2 * π)) + ((-(2 * t) : ℝ) : AddCircle (2 * π)) by
        rw [← AddCircle.coe_add, ← sub_eq_add_neg]]
      rw [hadd, hadd, hadd, hpi, hpi, hpi, zpow_one, zpow_neg_one, inv_neg, inv_one]
      rw [← mul_assoc ((-1 : ℂ) ^ k), ← mul_assoc ((-1 : ℂ) ^ k), hk, one_mul]
      simp only [hE]
      push_cast
      ring_nf
    have hb : OMA.S_mo_69641.besselI k y = (1 / (2 * π)) • ∫ s in (0 : ℝ)..2 * π, F s := by
      rw [hFdef]
      have h := fourierCoeff_eq_intervalIntegral (T := 2 * π) (OMA.S_mo_69641.wave y) k 0
      rw [zero_add] at h
      exact h
    rw [hI, intervalIntegral.integral_congr (g := fun t : ℝ => (-1 : ℂ) ^ k * F (π - 2 * t))
      (fun t _ => hpt t), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_mul F two_ne_zero π, hper2, hb]
    simp only [Complex.real_smul]
    push_cast
    ring
  have hP : HasSum (fun i : ℤ => (∫ t, fourier i t * G t ∂AddCircle.haarAddCircle) *
      OMA.S_mo_69641.besselI i x) (∫ t, V t * G t ∂AddCircle.haarAddCircle) := by
    have h := (fourierBasis (T := 2 * π)).hasSum_inner_mul_inner
      (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (star G))
      (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ V)
    have e1 : ∀ i : ℤ,
        inner ℂ (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (star G))
          (fourierBasis (T := 2 * π) i) *
        inner ℂ (fourierBasis (T := 2 * π) i)
          (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ V) =
        (∫ t, fourier i t * G t ∂AddCircle.haarAddCircle) * OMA.S_mo_69641.besselI i x := by
      intro i
      rw [show OMA.S_mo_69641.besselI i x = fourierCoeff (OMA.S_mo_69641.wave x) i from rfl,
        ← hVf, ← HilbertBasis.repr_apply_apply, fourierBasis_repr, fourierCoeff_toLp,
        coe_fourierBasis, ContinuousMap.inner_toLp]
      refine congrArg (· * fourierCoeff (⇑V) i) (integral_congr_ae (ae_of_all _ fun t => ?_))
      simp
    have e2 : inner ℂ (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (star G))
        (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ V) =
        ∫ t, V t * G t ∂AddCircle.haarAddCircle := by
      rw [ContinuousMap.inner_toLp]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp
    simp only [e1] at h
    rw [e2] at h
    exact h
  have hinj : Function.Injective (fun n : ℤ => 2 * n) := fun a b h =>
    mul_left_cancel₀ two_ne_zero h
  have hz : ∀ i ∉ Set.range (fun n : ℤ => 2 * n),
      (∫ t, fourier i t * G t ∂AddCircle.haarAddCircle) * OMA.S_mo_69641.besselI i x = 0 := by
    intro i hi
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' i
    · exact (hi ⟨k, hk.symm⟩).elim
    · rw [hk, hodd, zero_mul]
  have hS := (hinj.hasSum_iff hz).mpr hP
  convert hS using 1
  · funext n
    simp only [Function.comp_apply]
    rw [heven]
    ring
  · rw [hI, one_div]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hV, hG, OMA.S_mo_69641.wave, hE]
    rw [← Complex.exp_add, Complex.ofReal_cos, Complex.ofReal_cos, Complex.cos, Complex.cos]
    push_cast
    ring_nf
