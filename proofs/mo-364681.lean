import OMAStatements.S_mo_364681
import Mathlib

/-!
Differentiate the reciprocal potential on the positive ray.
For uniqueness the weighted derivative is constant and vanishes by Rolle’s theorem.
-/

open Set Filter Topology OMA.S_mo_364681 in
theorem OMA.solution : type_of% @OMA.S_mo_364681.main := by
  intro a b c d ha hab hdc
  have hb := ha.trans hab
  have hba := sub_pos.mpr hab
  have constancy (f : ℝ → ℝ) (hf : ∀ x, 0 < x → HasDerivAt f 0 x)
      (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : f x = f y :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
      (fun _ hz => (hf _ hz).deriv) hx hy
  constructor
  · intro Φ
    let C := (c - d) * a * b / (b - a)
    have hc : 0 < C := by unfold C; exact div_pos (mul_pos (mul_pos (sub_pos.mpr hdc) ha) hb) hba
    have h (x : ℝ) (_hx : 0 < x) : deriv Φ x = -C / x ^ 2 := by
      have e : Φ = fun y => (d * b - c * a) / (b - a) + C / y := by
        funext y
        unfold Φ radialPotential C
        rw [div_eq_mul_inv _ ((b - a) * y), mul_inv_rev]
        ring
      rw [e, deriv_const_add, deriv_const_div_id]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold Φ radialPotential
      field_simp
      ring
    · unfold Φ radialPotential
      field_simp
      ring
    · intro x hx
      rw [h x hx]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (sq_pos_of_pos hx)
    · intro x hx
      have he : deriv Φ =ᶠ[𝓝 x] fun y => -C / y ^ 2 := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using h y hy
      rw [he.deriv_eq, h x hx, deriv_const_div (-C) (d := fun y : ℝ => y ^ 2)
        (by fun_prop) (pow_ne_zero 2 hx.ne')]
      rw [deriv_fun_pow (hasDerivAt_id' x).differentiableAt, (hasDerivAt_id' x).deriv]
      field_simp
      ring
  · intro w hw hd he h₁ h₂ x hx
    have H (y : ℝ) (hy : 0 < y) : HasDerivAt (fun z => z ^ 2 * deriv w z) 0 y := by
      convert! ((hasDerivAt_id' y).pow 2).mul (hd y hy).hasDerivAt using 1
      simp only [Pi.pow_apply]
      rw [eq_neg_of_add_eq_zero_left (he y hy)]
      field_simp
      ring
    obtain ⟨z, hz, hz'⟩ := exists_deriv_eq_zero (f := w) hab
      (fun y hy => (hw y (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
      (h₁.trans h₂.symm)
    have hw0 (y : ℝ) (hy : 0 < y) : HasDerivAt w 0 y := by
      have e := constancy _ H y z hy (ha.trans hz.1)
      rw [hz', mul_zero] at e
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 hy.ne') ▸ (hw y hy).hasDerivAt
    exact (constancy w hw0 x a hx ha).trans h₁
