import OMAStatements.S_mo_279575
import Mathlib

/-!
The digamma function is the derivative of the convex function `log ∘ Gamma` on `(0, ∞)`, hence
monotone there. Rolle on `[1, 2]` (where `Gamma 1 = Gamma 2 = 1`) gives a zero `x₀`. The
functional equation gives `ψ (x + 1) = ψ x + 1 / x`, so two zeros `y₁ < y₂` would give
`1 / y₁ ≤ 1 / y₂`, which is absurd. For `x > x₀`, `ψ x > 0` and hence `Gamma' x > 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279575.main := by
  have F0 : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ Real.Gamma x := by
    intro x hx
    refine Real.differentiableAt_Gamma (fun m => ?_)
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    intro h
    linarith
  have hpos : ∀ x : ℝ, 0 < x → 0 < Real.Gamma x := fun x hx => Real.Gamma_pos_of_pos hx
  have F1 : ∀ x : ℝ, OMA.S_mo_279575.digamma x = deriv Real.Gamma x / Real.Gamma x :=
    fun _ => rfl
  have hlog : ∀ x : ℝ, 0 < x →
      deriv (Real.log ∘ Real.Gamma) x = OMA.S_mo_279575.digamma x := by
    intro x hx
    rw [F1]
    exact deriv.log (F0 x hx) (hpos x hx).ne'
  have F2 : MonotoneOn OMA.S_mo_279575.digamma (Set.Ioi 0) := by
    have hm := Real.convexOn_log_Gamma.monotoneOn_deriv (fun x hx =>
      (Real.differentiableAt_log (hpos x hx).ne').comp x (F0 x hx))
    intro a ha b hb hab
    rw [← hlog a ha, ← hlog b hb]
    exact hm ha hb hab
  have F3 : ∀ x : ℝ, 0 < x →
      OMA.S_mo_279575.digamma (x + 1) = OMA.S_mo_279575.digamma x + 1 / x := by
    intro x hx
    have h1 : deriv (fun y => Real.Gamma (y + 1)) x = deriv (fun y => y * Real.Gamma y) x :=
      Filter.EventuallyEq.deriv_eq (by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact Real.Gamma_add_one (ne_of_gt hy))
    rw [deriv_comp_add_const] at h1
    have h2 : deriv (fun y => y * Real.Gamma y) x = 1 * Real.Gamma x + x * deriv Real.Gamma x :=
      ((hasDerivAt_id' x).mul (F0 x hx).hasDerivAt).deriv
    have hΓ : Real.Gamma x ≠ 0 := (hpos x hx).ne'
    rw [F1, F1, h1, h2, Real.Gamma_add_one hx.ne', div_add_div _ _ hΓ hx.ne',
      div_eq_div_iff (mul_ne_zero hx.ne' hΓ) (mul_ne_zero hΓ hx.ne')]
    ring
  have F5 : ∀ y₁ y₂ : ℝ, 0 < y₁ → y₁ < y₂ → OMA.S_mo_279575.digamma y₁ = 0 →
      OMA.S_mo_279575.digamma y₂ = 0 → False := by
    intro y₁ y₂ h1 hlt e1 e2
    have a := F3 y₁ h1
    have b := F3 y₂ (by linarith)
    rw [e1, zero_add] at a
    rw [e2, zero_add] at b
    have hm := F2 (Set.mem_Ioi.mpr (by linarith) : y₁ + 1 ∈ Set.Ioi (0 : ℝ))
      (Set.mem_Ioi.mpr (by linarith) : y₂ + 1 ∈ Set.Ioi (0 : ℝ)) (by linarith)
    rw [a, b] at hm
    linarith [one_div_lt_one_div_of_lt h1 hlt]
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero (f := Real.Gamma) (by norm_num : (1 : ℝ) < 2)
    (fun x hx => (F0 x (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (by rw [Real.Gamma_one, Real.Gamma_two])
  have hc0 : 0 < c := by linarith [hc.1]
  have hψc : OMA.S_mo_279575.digamma c = 0 := by
    rw [F1, hdc, zero_div]
  refine ⟨c, hc0, hψc, ?_, ?_⟩
  · intro y hy hψy
    rcases lt_trichotomy y c with h | h | h
    · exact (F5 y c hy h hψy hψc).elim
    · exact h
    · exact (F5 c y hc0 h hψc hψy).elim
  · refine strictMonoOn_of_deriv_pos (convex_Ioi c)
      (fun x hx => (F0 x (by linarith [Set.mem_Ioi.mp hx])).continuousAt.continuousWithinAt)
      (fun x hx => ?_)
    rw [interior_Ioi] at hx
    have hx' : c < x := hx
    have hge := F2 (Set.mem_Ioi.mpr hc0) (Set.mem_Ioi.mpr (by linarith)) hx'.le
    rw [hψc] at hge
    have hne : OMA.S_mo_279575.digamma x ≠ 0 := fun h => F5 c x hc0 hx' hψc h
    have hp : 0 < OMA.S_mo_279575.digamma x := lt_of_le_of_ne hge (Ne.symm hne)
    rw [F1] at hp
    exact (div_pos_iff_of_pos_right (hpos x (by linarith))).mp hp
