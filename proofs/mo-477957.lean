import OMAStatements.S_mo_477957
import Mathlib

/-!
Sum the principal terms using the unit direction condition. The amplitude
has constant squared norm since its velocity is purely tangential.
Integrating the phase gives an explicit solution.
-/

open OMA.S_mo_477957 in
theorem OMA.solution : type_of% @OMA.S_mo_477957.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d h w a u v b x y p hh hw E utt uxx
    have he : ‖E‖ ^ 2 = h⁻¹ := by
      simp [E, Complex.norm_exp, inv_pow, Real.sq_sqrt hh.le]
    have hw' : ∑ k, (w k : ℂ) ^ 2 = 1 := by exact_mod_cast hw
    have sum : (∑ k, uxx k) = E * (-(1 / (h : ℂ) ^ 2) * u +
        2 * Complex.I / (h : ℂ) * (∑ k, (w k : ℂ) * x k) + ∑ k, y k) := by
      calc
        _ = E * ((-(1 / (h : ℂ) ^ 2) * u) * (∑ k, (w k : ℂ) ^ 2) +
            2 * Complex.I / (h : ℂ) * (∑ k, (w k : ℂ) * x k) + ∑ k, y k) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          unfold uxx
          push_cast
          ring
        _ = _ := by rw [hw', mul_one]
    rw [sum, norm_mul, mul_pow, he]
    unfold utt
    push_cast
    ring
  · intro h c f g s _ hf
    have hd := (((hasDerivAt_id' s).const_mul c).div_const h).ofReal_comp
    unfold wkbOsc
    convert! (((hd.const_mul Complex.I).cexp.const_mul
      (((Real.sqrt h)⁻¹ : ℝ) : ℂ)).mul hf) using 1
    push_cast
    ring
  · intro b a hb s
    have hd (t : ℝ) : HasDerivAt (fun r => ‖b r‖ ^ 2) 0 t := by
      convert! (hb t).norm_sq using 1
      rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
      simp [-Complex.ofReal_pow]
      ring
    exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) s 0
  · intro u a A hA
    let p := fun s => -(Complex.I / 2) * ((A s - A 0 : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ)
    let b := fun s => Complex.exp (p s) * u
    have hn (s : ℝ) : ‖b s‖ ^ 2 = ‖u‖ ^ 2 := by
      simp [b, p, Complex.norm_exp, -Complex.ofReal_pow]
    refine ⟨b, by simp [b,p], hn, fun s => ?_⟩
    rw [hn]
    have hd := ((((hA s).sub_const (A 0)).ofReal_comp.const_mul
      (-(Complex.I / 2))).mul_const (((‖u‖ ^ 2 : ℝ) : ℂ))).cexp
    convert! hd.mul_const u using 1
    unfold b p
    ring
