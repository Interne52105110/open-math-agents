import OMAStatements.S_mo_256694
import Mathlib

/-!
Restrict the nonnegative energy to the smaller ball. Bound the cross term by two completed squares and use the given integral identity.
-/

open OMA.S_mo_256694 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_256694.main := by
  intro r u φ f g h hr B D q dot hu hφ ha hb hc hd he hid
  have hm : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have hm' : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  have sub : B ⊆ D := by
    intro x hx
    exact lt_trans hx (show r ^ 2 < (2 * r) ^ 2 by nlinarith)
  have bound := setIntegral_mono_set ha
    (by filter_upwards with x; change 0 ≤ φ x ^ 2 * q (g x); unfold q; positivity)
    (show B ≤ᵐ[volume] D from Filter.Eventually.of_forall fun _ hx => sub hx)
  have eq : (∫ x in B, q (g x)) = ∫ x in B, φ x ^ 2 * q (g x) := by
    apply setIntegral_congr_fun hm
    intro x hx
    simp [hφ x hx]
  rw [eq]
  apply bound.trans
  have hsource := setIntegral_mono_on he hd hm' (by
    intro x hx
    rw [← neg_mul, ← neg_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_abs _) (hu x hx)) (sq_nonneg _))
  have hy := setIntegral_mono_on (hb.const_mul (-2 : ℝ)) (ha.add (hc.const_mul (4 : ℝ))) hm' (by
    intro x _
    dsimp [q, dot]
    nlinarith only [sq_nonneg (φ x * g x 0 + 2 * u x * h x 0),
      sq_nonneg (φ x * g x 1 + 2 * u x * h x 1)])
  simp only [Pi.add_apply] at hy
  rw [integral_add ha (hc.const_mul (4 : ℝ)), integral_const_mul, integral_const_mul] at hy
  linarith
