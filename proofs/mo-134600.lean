import OMAStatements.S_mo_134600
import Mathlib

/-!
Near `s`, the weight does not vanish, so `weight t * zeta t = completed t` there, and the completed
function is symmetric under `t ↦ 1 - t`. Hence `weight t * zeta t - weight (1 - t) * zeta (1 - t)`
vanishes near `s`, its derivative at `s` is zero, and this gives `D * completed s = -N`.
-/

open OMA.S_mo_134600 in
theorem OMA.solution : type_of% @OMA.S_mo_134600.main := by
  intro xi s hs0 hs1 hd1 hd2 hw1 hw2 D N hD
  have key : ∀ t : ℂ, t ≠ 0 → weight xi t ≠ 0 → weight xi t * riemannZeta t = completed xi t := by
    intro t ht hW
    have hG : Complex.Gammaℝ t ≠ 0 := by
      intro h
      apply hW
      rw [weight, h, mul_zero]
    rw [riemannZeta_def_of_ne_zero ht, weight, completed]
    linear_combination ((if xi then t * (t - 1) / 2 else 1) * completedRiemannZeta t) *
      mul_inv_cancel₀ hG
  have sym : ∀ t : ℂ, completed xi (1 - t) = completed xi t := by
    intro t
    rw [completed, completed, completedRiemannZeta_one_sub]
    split_ifs <;> ring
  have hev : ∀ᶠ t in nhds s,
      weight xi t * riemannZeta t - weight xi (1 - t) * riemannZeta (1 - t) = 0 := by
    have c2 : ContinuousAt (fun t => weight xi (1 - t)) s :=
      ContinuousAt.comp (g := weight xi) (f := fun t : ℂ => 1 - t) (x := s) hd2.continuousAt
        (by fun_prop)
    filter_upwards [hd1.continuousAt.eventually_ne hw1, c2.eventually_ne hw2,
      eventually_ne_nhds hs0, eventually_ne_nhds hs1] with t h1 h2 h3 h4
    rw [key t h3 h1, key (1 - t) (sub_ne_zero.mpr h4.symm) h2, sym t, sub_self]
  have h1s : (1 - s) ≠ 1 := by
    intro h
    apply hs0
    linear_combination -h
  have hz1 := (differentiableAt_riemannZeta hs1).hasDerivAt
  have hz2 := (differentiableAt_riemannZeta h1s).hasDerivAt
  have hsub : HasDerivAt (fun t : ℂ => 1 - t) (-1) s := (hasDerivAt_id' s).const_sub 1
  have hW2 : HasDerivAt (fun t => weight xi (1 - t)) (deriv (weight xi) (1 - s) * -1) s :=
    hd2.hasDerivAt.comp s hsub
  have hZ2 : HasDerivAt (fun t => riemannZeta (1 - t)) (deriv riemannZeta (1 - s) * -1) s :=
    hz2.comp s hsub
  have hG := (hd1.hasDerivAt.mul hz1).sub (hW2.mul hZ2)
  have hG0 : HasDerivAt
      (fun t => weight xi t * riemannZeta t - weight xi (1 - t) * riemannZeta (1 - t)) 0 s :=
    (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hev
  have E := hG.unique hG0
  have k1 := key s hs0 hw1
  have k2 : weight xi (1 - s) * riemannZeta (1 - s) = completed xi s := by
    rw [key (1 - s) (sub_ne_zero.mpr hs1.symm) hw2, sym]
  have hDL : D * completed xi s = -N := by
    simp only [D, N]
    linear_combination E - (deriv (weight xi) s * (weight xi s)⁻¹) * k1
      - (deriv (weight xi) (1 - s) * (weight xi (1 - s))⁻¹) * k2
      + (deriv (weight xi) s * riemannZeta s) * mul_inv_cancel₀ hw1
      + (deriv (weight xi) (1 - s) * riemannZeta (1 - s)) * mul_inv_cancel₀ hw2
  refine ⟨(eq_div_iff hD).mpr ?_, ?_⟩
  · rw [mul_comm]
    exact hDL
  · constructor
    · intro h
      rw [h, mul_zero] at hDL
      linear_combination hDL
    · intro h
      rw [h, neg_zero] at hDL
      exact (mul_eq_zero.mp hDL).resolve_left hD
