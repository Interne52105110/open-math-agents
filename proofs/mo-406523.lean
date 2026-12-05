import OMAStatements.S_mo_406523
import Mathlib

/-!
The statement is false. Take f(t, x) = x 0 / t, analytic on t > 0. Then dt f t x = -x 0 / t ^ 2,
its time derivative is 2 x 0 / t ^ 3, and lap f = 0 since f is affine in x, so the equation holds.
But for fixed t the function x ↦ -x 0 / t ^ 2 is unbounded on the open sets {x | c < x 0}, which
have positive Lebesgue measure, so its essential supremum is infinite and no bound C t ^ (-4/3)
can hold.
-/

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406523.main) := by
  intro h
  have hdt : ∀ (x : Fin 3 → ℝ) (s : ℝ), s ≠ 0 →
      OMA.S_mo_406523.dt (fun z => z.2 0 * z.1⁻¹) s x = x 0 * -(s ^ 2)⁻¹ := by
    intro x s hs
    exact ((hasDerivAt_inv hs).const_mul (x 0)).deriv
  have hlap : ∀ t (x : Fin 3 → ℝ), OMA.S_mo_406523.lap (fun z => z.2 0 * z.1⁻¹) t x = 0 := by
    intro t x
    simp [OMA.S_mo_406523.lap, Fin.sum_univ_three]
  have hf : ContDiffOn ℝ ⊤ (fun z : ℝ × (Fin 3 → ℝ) => z.2 0 * z.1⁻¹) {z | 0 < z.1} :=
    ((contDiff_apply ℝ ℝ (0 : Fin 3)).comp contDiff_snd).contDiffOn.mul
      (contDiff_fst.contDiffOn.inv (fun z hz => (show (0 : ℝ) < z.1 from hz).ne'))
  have hpde : ∀ t : ℝ, 0 < t → ∀ x : Fin 3 → ℝ,
      deriv (fun s => OMA.S_mo_406523.dt (fun z => z.2 0 * z.1⁻¹) s x) t
        + (2 / t) * OMA.S_mo_406523.dt (fun z => z.2 0 * z.1⁻¹) t x
        - t ^ (-4/3 : ℝ) * OMA.S_mo_406523.lap (fun z => z.2 0 * z.1⁻¹) t x = 0 := by
    intro t ht x
    have hev : (fun s => OMA.S_mo_406523.dt (fun z => z.2 0 * z.1⁻¹) s x)
        =ᶠ[nhds t] (fun s => x 0 * -(s ^ 2)⁻¹) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      exact hdt x s hs.ne'
    have hd : HasDerivAt (fun s : ℝ => x 0 * -(s ^ 2)⁻¹)
        (x 0 * -(-(((2 : ℕ) : ℝ) * t ^ (2 - 1)) / (t ^ 2) ^ 2)) t := ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.ne')).neg.const_mul (x 0)
    have ht0 := ht.ne'
    rw [hev.deriv_eq, hd.deriv, hdt x t ht.ne', hlap]
    field_simp
    ring
  obtain ⟨C, -, T, hT, hb⟩ := h _ hf hpde
  have hle := hb T le_rfl
  have hae := ae_le_eLpNormEssSup (μ := volume)
    (f := OMA.S_mo_406523.dt (fun z => z.2 0 * z.1⁻¹) T)
  have hnull : volume {x : Fin 3 → ℝ | ¬ ‖OMA.S_mo_406523.dt (fun z => z.2 0 * z.1⁻¹) T x‖ₑ
      ≤ ENNReal.ofReal (C * T ^ (-4/3 : ℝ))} = 0 := by
    rw [← ae_iff]
    filter_upwards [hae] with x hx
    exact hx.trans hle
  have hT2 : 0 < T ^ 2 := by positivity
  have hU : IsOpen {x : Fin 3 → ℝ | (|C * T ^ (-4/3 : ℝ)| + 1) * T ^ 2 < x 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have hne : ({x : Fin 3 → ℝ | (|C * T ^ (-4/3 : ℝ)| + 1) * T ^ 2 < x 0}).Nonempty :=
    ⟨fun _ => (|C * T ^ (-4/3 : ℝ)| + 1) * T ^ 2 + 1, by simp⟩
  refine (hU.measure_pos volume hne).ne' (measure_mono_null ?_ hnull)
  intro x hx
  have hx' : (|C * T ^ (-4/3 : ℝ)| + 1) * T ^ 2 < x 0 := hx
  have h1 : |C * T ^ (-4/3 : ℝ)| + 1 < x 0 * (T ^ 2)⁻¹ := by
    have := mul_lt_mul_of_pos_right hx' (inv_pos.2 hT2)
    rwa [mul_inv_cancel_right₀ hT2.ne'] at this
  have h2 : |C * T ^ (-4/3 : ℝ)| + 1 ≤ |x 0 * -(T ^ 2)⁻¹| := by
    rw [mul_neg, abs_neg]
    exact h1.le.trans (le_abs_self _)
  show ¬ ‖OMA.S_mo_406523.dt (fun z => z.2 0 * z.1⁻¹) T x‖ₑ ≤ ENNReal.ofReal (C * T ^ (-4/3 : ℝ))
  rw [hdt x T hT.ne', Real.enorm_eq_ofReal_abs, not_le,
    ENNReal.ofReal_lt_ofReal_iff (by linarith [abs_nonneg (C * T ^ (-4/3 : ℝ))])]
  linarith [le_abs_self (C * T ^ (-4/3 : ℝ))]
