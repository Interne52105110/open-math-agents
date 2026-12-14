import OMAStatements.S_mo_313080
import Mathlib

/-!
The derivative of the weighted first derivative gives the weighted generator.
Integrate by parts with either test function, then with the constant one.
-/

open MeasureTheory OMA.S_mo_313080 in
theorem OMA.solution : type_of% @OMA.S_mo_313080.main := by
  intro U f g hU hf hg sf sg
  let w := fun x => Real.exp (-U x)
  have cw : Continuous w := hU.continuous.neg.rexp
  have parts (a b : ℝ → ℝ) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
      (sa : HasCompactSupport a) :
      (∫ x, langevinGen U a x * b x * w x) = -(∫ x, deriv a x * deriv b x * w x) := by
    have da : ContDiff ℝ 1 (deriv a) := ha.deriv'
    let v := deriv a * w
    let V := langevinGen U a * w
    have dv (x : ℝ) : HasDerivAt v (V x) x := by
      have hw : HasDerivAt w (Real.exp (-U x) * -deriv U x) x :=
        (((hU.differentiable one_ne_zero) x).hasDerivAt.neg).exp
      have h := ((da.differentiable one_ne_zero x).hasDerivAt.mul hw)
      have he : V x = deriv (deriv a) x * w x +
          deriv a x * (Real.exp (-U x) * -deriv U x) := by
        change (deriv (deriv a) x - deriv U x * deriv a x) * Real.exp (-U x) =
          deriv (deriv a) x * Real.exp (-U x) + deriv a x * (Real.exp (-U x) * -deriv U x)
        ring
      rw [he]
      exact h
    have sv : HasCompactSupport v := sa.deriv.mul_right
    have sV : HasCompactSupport V := by
      rw [show V = deriv v from funext fun x => (dv x).deriv.symm]
      exact sv.deriv
    have cv : Continuous v := da.continuous.mul cw
    have cV : Continuous V :=
      (da.continuous_deriv_one.sub (hU.continuous_deriv_one.mul da.continuous)).mul cw
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := b) (u' := deriv b) (v := v) (v' := V)
      (fun x _ => (hb.differentiable (by norm_num) x).hasDerivAt) (fun x _ => dv x)
      ((hb.continuous.mul cV).integrable_of_hasCompactSupport sV.mul_left)
      (((hb.continuous_deriv (by norm_num)).mul cv).integrable_of_hasCompactSupport sv.mul_left)
      ((hb.continuous.mul cv).integrable_of_hasCompactSupport sv.mul_left)
    simpa only [V, v, Pi.mul_apply, mul_assoc, mul_comm, mul_left_comm] using h
  refine ⟨parts f g hf hg sf, ?_, ?_⟩
  · rw [parts f g hf hg sf]
    simpa only [w, mul_assoc, mul_comm, mul_left_comm] using (parts g f hg hf sg).symm
  · simpa [w] using parts f (fun _ => 1) hf contDiff_const sf
