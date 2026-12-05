import OMAStatements.S_mo_327608
import Mathlib

/-!
Let `Φ t = p t (y t - x t)`. By the product rule, the adjoint equation and stationarity,
`Φ' = - d`, so by the fundamental theorem of calculus `∫ d = - p b (y b - x b)` (as
`y a = x a`). Linearity of the integral then gives the gap identity, and monotonicity of
the integral gives the envelope bounds.
-/

theorem OMA.solution : type_of% @OMA.S_mo_327608.main := by
  intro E U _ _ _ _ a b hab A B x y u v L F D p q _ _ hx hy hi hp hadj hstat l k d r s gap hk hl hd
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun t => p t (y t - x t)) (-d t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have hz := (hy t ht).sub (hx t ht)
    have h := (hp t ht).clm_apply hz
    have e1 := hadj t ht (y t - x t)
    have e2 := hstat t ht (v t - u t)
    have e3 : d t = D t (y t - x t, 0) + D t (0, v t - u t) := by
      rw [← map_add]
      simp only [d, Prod.mk_add_mk, add_zero, zero_add]
    have e4 : p t (A t (y t) + B t (v t) - (A t (x t) + B t (u t)))
        = p t (A t (y t - x t)) + p t (B t (v t - u t)) := by
      simp only [map_sub, map_add]
      abel
    have hval : q t ((y - x) t) + p t (A t (y t) + B t (v t) - (A t (x t) + B t (u t)))
        = -d t := by
      rw [Pi.sub_apply]
      linarith
    exact h.congr_deriv hval
  have hK : (∫ t in a..b, d t) = -(p b (y b - x b)) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hd.neg
    rw [intervalIntegral.integral_neg, hi, sub_self, map_zero, sub_zero] at this
    linarith
  have hr : (∫ t in a..b, r t)
      = (∫ t in a..b, k t) - (∫ t in a..b, l t) - ∫ t in a..b, d t := by
    simp only [r]
    rw [intervalIntegral.integral_sub (f := fun t => k t - l t) (hk.sub hl) hd,
      intervalIntegral.integral_sub hk hl]
  have h1 : gap = (∫ t in a..b, r t) + s := by
    rw [hr]
    simp only [gap, s]
    linarith
  refine ⟨h1, fun lo up hlo hup hb => ?_⟩
  have hri : IntervalIntegrable r MeasureTheory.volume a b := (hk.sub hl).sub hd
  have i1 := intervalIntegral.integral_mono_on hab hlo hri (fun t ht => (hb t ht).1)
  have i2 := intervalIntegral.integral_mono_on hab hri hup (fun t ht => (hb t ht).2)
  rw [h1]
  constructor <;> linarith
