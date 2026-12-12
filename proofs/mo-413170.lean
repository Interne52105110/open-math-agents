import OMAStatements.S_mo_413170
import Mathlib

/-!
Use conjugate symmetry and Cauchy-Schwarz for the algebraic claims.
On each real line the squared norm is quadratic, so differentiate
the logarithm of a quadratic twice. The mixed term vanishes by parity.
-/

open Filter in
open OMA.S_mo_413170 in
theorem OMA.solution : type_of% @OMA.S_mo_413170.main := by
  intro V _ _ a ha
  have hn := norm_pos_iff.mpr ha
  have diag (x : V) : fubiniStudyForm a x x =
      (((‖x‖^2 * ‖a‖^2 - ‖inner ℂ a x‖^2) / ‖a‖^4 : ℝ) : ℂ) := by
    unfold fubiniStudyForm
    rw [inner_self_eq_norm_sq_to_K, ← inner_conj_symm (𝕜 := ℂ) x a, Complex.conj_mul']
    push_cast
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    unfold fubiniStudyForm
    rw [map_div₀, map_sub, map_mul, map_mul, inner_conj_symm, inner_conj_symm,
      inner_conj_symm, Complex.conj_ofReal, Complex.conj_ofReal, mul_comm (inner ℂ a x)]
  · intro c hc x y
    have e (u v : V) : inner ℂ (c • u) (c • v) = (‖c‖ : ℂ)^2 * inner ℂ u v := by
      rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul']
    unfold fubiniStudyForm
    rw [e, e, e, norm_smul]
    push_cast
    have h : (‖c‖ : ℂ)^4 ≠ 0 := by exact pow_ne_zero _ (by exact_mod_cast norm_ne_zero_iff.mpr hc)
    convert mul_div_mul_left
      (inner ℂ x y * (‖a‖ : ℂ)^2 - inner ℂ x a * inner ℂ a y) ((‖a‖ : ℂ)^4) h using 2 <;> ring
  · intro c x
    unfold fubiniStudyForm
    rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    push_cast
    constructor <;> ring_nf <;> simp
  · intro x
    rw [diag, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, div_nonneg (sub_nonneg.mpr ?_) (by positivity), ?_⟩
    · rw [mul_comm, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm a x) 2
    · intro h hx
      rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
      have := norm_pos_iff.mpr hx
      positivity
  · intro x r
    have quad (b c : ℝ) :
        deriv (deriv (fun t : ℝ => Real.log (‖a‖^2 + b*t + t^2*c))) 0 =
          (2*c*‖a‖^2 - b^2) / ‖a‖^4 := by
      let q := fun t : ℝ => ‖a‖^2 + b*t + t^2*c
      have dq (t : ℝ) : HasDerivAt q (b + 2*t*c) t := by
        simpa [q] using! (((hasDerivAt_id' t).const_mul b).const_add (‖a‖^2)).add
          (((hasDerivAt_id' t).pow 2).mul_const c)
      have hq : q 0 ≠ 0 := by simp [q, ha]
      have e : deriv (fun t => Real.log (q t)) =ᶠ[nhds (0 : ℝ)]
          (fun t => (b + 2*t*c) / q t) := by
        filter_upwards [(dq 0).continuousAt.eventually_ne hq] with t ht
        exact ((dq t).log ht).deriv
      have dn : HasDerivAt (fun t : ℝ => b + 2*t*c) (2*c) 0 := by
        simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const c).const_add b)
      change deriv (deriv (fun t => Real.log (q t))) 0 = _
      rw [e.deriv_eq, (dn.fun_div (dq 0) hq).deriv]
      simp [q]
      ring
    have ex : (fun t : ℝ => ‖a + (t : ℂ) • x‖^2) =
        (fun t => ‖a‖^2 + (2*(inner ℂ a x).re)*t + t^2*‖x‖^2) := by
      funext t
      rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul]
      simp [mul_pow]
      ring
    have ey : (fun t : ℝ => ‖a + ((t : ℂ)*Complex.I) • x‖^2) =
        (fun t => ‖a‖^2 + (-2*(inner ℂ a x).im)*t + t^2*‖x‖^2) := by
      funext t
      rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, norm_mul]
      simp [mul_pow]
      ring
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [fun t => congrFun ex t, fun t => congrFun ey t]
      rw [quad, quad, diag, Complex.ofReal_re, Complex.sq_norm, Complex.normSq_apply]
      ring
    · have e := quad 0 r
      simp only [zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at e
      rw [e]
      field_simp
      ring
    · let f := fun u : ℝ => deriv (fun t : ℝ => Real.log (‖a + (t : ℂ) • x‖^2 + u^2*r)) 0
      have e : (fun u => f (-u)) = f := by funext u; simp [f]
      have h := deriv_comp_neg f 0
      rw [e, neg_zero] at h
      change deriv f 0 = 0
      linarith
