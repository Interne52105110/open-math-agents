import OMAStatements.S_mo_453867
import Mathlib

/-!
Differentiate the two sine products separately and use sine addition
for the jump. At resonance the first sine eigenfunction contradicts the identity.
-/

open OMA.S_mo_453867 in
theorem OMA.solution : type_of% @OMA.S_mo_453867.main := by
  constructor
  · intro L lam x hL hl hb hx hxL k f g df dg
    have hk : 0 < k := Real.sqrt_pos.mpr hl
    have hsq : k ^ 2 = lam := Real.sq_sqrt hl.le
    have hkl : k * L < Real.pi := by
      rw [← lt_div_iff₀ hL]
      have hp := div_pos Real.pi_pos hL
      nlinarith
    have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hL) hkl
    have d (y : ℝ) : HasDerivAt (fun t => k * t) k y := by
      simpa using (hasDerivAt_id' y).const_mul k
    have e (y : ℝ) : HasDerivAt (fun t => k * (L - t)) (-k) y := by
      simpa using ((hasDerivAt_id' y).const_sub L).const_mul k
    refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [green1D, min_eq_right hx.le]
    · simp [green1D, max_eq_right hxL.le]
    · intro y hy
      rw [green1D, min_eq_right hy, max_eq_left hy]
    · intro y hy
      rw [green1D, min_eq_left hy, max_eq_right hy]
    · intro y
      unfold f df
      convert (((d y).sin.mul_const (Real.sin (k * (L - x)))).neg.div_const
        (k * Real.sin (k * L))) using 1 <;> try rfl
      field_simp
    · intro y
      unfold df f
      convert (((d y).cos.mul_const (Real.sin (k * (L - x)))).neg.div_const
        (Real.sin (k * L))) using 1 <;> try rfl
      rw [← hsq]
      field_simp
    · intro y
      unfold g dg
      convert (((e y).sin.const_mul (Real.sin (k * x))).neg.div_const
        (k * Real.sin (k * L))) using 1 <;> try rfl
      field_simp
    · intro y
      unfold dg g
      convert (((e y).cos.const_mul (Real.sin (k * x))).div_const
        (Real.sin (k * L))) using 1 <;> try rfl
      rw [← hsq]
      field_simp
    · unfold dg df
      rw [← sub_div, sub_neg_eq_add, ← Real.sin_add, show k*x + k*(L-x) = k*L by ring,
        div_self hs.ne']
  · rintro L x hL hx hxL ⟨g, hg⟩
    let a := Real.pi / L
    have ha : 0 < a := div_pos Real.pi_pos hL
    have he : a * L = Real.pi := div_mul_cancel₀ _ hL.ne'
    have hp := Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hx)
      ((mul_lt_mul_of_pos_left hxL ha).trans_eq he)
    have d (y : ℝ) : HasDerivAt (fun t => a * t) a y := by
      simpa using (hasDerivAt_id' y).const_mul a
    have h := hg (fun t => Real.sin (a*t)) (fun t => Real.cos (a*t) * a)
      (fun t => -(a^2 * Real.sin (a*t))) (fun y => (d y).sin)
      (fun y => by
        rw [show -(a^2 * Real.sin (a*y)) = -Real.sin (a*y) * a * a by ring]
        exact (d y).cos.mul_const a)
      (by simp) (by rw [he, Real.sin_pi])
    change (∫ y in (0 : ℝ)..L, g y * (-(a^2 * Real.sin (a*y)) + a^2 * Real.sin (a*y))) = _ at h
    simp at h
    exact hp.ne h
