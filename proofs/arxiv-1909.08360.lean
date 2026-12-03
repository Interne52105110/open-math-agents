import OMAStatements.S_arxiv_1909_08360
import Mathlib

/-!
Let F be the explicit formula (in each of the cases ν = lam and ν ≠ lam). It satisfies the same
ODE F' = forcing * exp (-lam t) - ν F with F 0 = w₀. Then D t = (W t - F t) * exp (ν t) has
right derivative 0 on [0, ∞), hence is constant there, equal to D 0 = 0, so W t = F t.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08360.main := by
  intro ν lam _ _ w₀ forcing W hW0 hW t ht
  have hE : ∀ a s : ℝ, HasDerivAt (fun y => Real.exp (a * y)) (Real.exp (a * s) * (a * 1)) s :=
    fun a s => ((hasDerivAt_id' (x := s)).const_mul a).exp
  have key : ∀ F : ℝ → ℝ, F 0 = w₀ →
      (∀ s, HasDerivAt F (forcing * Real.exp (-lam * s) - ν * F s) s) → W t = F t := by
    intro F hF0 hF
    have hD : ∀ x : ℝ, 0 ≤ x →
        HasDerivWithinAt (fun y => (W y - F y) * Real.exp (ν * y)) 0 (Set.Ici 0) x := by
      intro x hx
      exact (((hW x hx).sub (hF x).hasDerivWithinAt).mul
        (hE ν x).hasDerivWithinAt).congr_deriv (by rw [Pi.sub_apply]; ring)
    have hc : (W t - F t) * Real.exp (ν * t) = (W 0 - F 0) * Real.exp (ν * 0) :=
      constant_of_has_deriv_right_zero
        (fun x hx => (hD x hx.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
        (fun x hx => (hD x hx.1).mono (Set.Ici_subset_Ici.mpr hx.1)) t ⟨ht, le_rfl⟩
    rw [hW0, hF0, sub_self, zero_mul] at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right (Real.exp_pos _).ne')
  rw [OMA.S_arxiv_1909_08360.vorticityFormula]
  by_cases h : ν = lam
  · rw [if_pos h]
    subst h
    have hFd : ∀ s, HasDerivAt
        (fun s => Real.exp (-ν * s) * w₀ + s * Real.exp (-ν * s) * forcing)
        (forcing * Real.exp (-ν * s) -
          ν * (Real.exp (-ν * s) * w₀ + s * Real.exp (-ν * s) * forcing)) s := fun s =>
      (((hE (-ν) s).mul_const w₀).add
        (((hasDerivAt_id' (x := s)).mul (hE (-ν) s)).mul_const forcing)).congr_deriv (by ring)
    exact key _ (by simp) hFd
  · rw [if_neg h]
    have hc : forcing / (ν - lam) * (ν - lam) = forcing := div_mul_cancel₀ forcing (sub_ne_zero.mpr h)
    have hFd : ∀ s, HasDerivAt
        (fun s => Real.exp (-ν * s) * w₀ +
          forcing / (ν - lam) * (Real.exp (-lam * s) - Real.exp (-ν * s)))
        (forcing * Real.exp (-lam * s) - ν * (Real.exp (-ν * s) * w₀ +
          forcing / (ν - lam) * (Real.exp (-lam * s) - Real.exp (-ν * s)))) s := fun s =>
      (((hE (-ν) s).mul_const w₀).add
        (((hE (-lam) s).sub (hE (-ν) s)).const_mul (forcing / (ν - lam)))).congr_deriv
        (by linear_combination Real.exp (-lam * s) * hc)
    exact key _ (by simp) hFd
