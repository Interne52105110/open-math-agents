import OMAStatements.S_mo_482705
import Mathlib

/-!
Multiplying a meromorphic function by a function that is analytic and nonzero at a point does
not change its order there. The archimedean factor is a finite product of powers of complex
Gamma factors evaluated at points of positive real part (since min a.1 a.2 < i), where the
complex Gamma factor is analytic (its inverse is entire) and nonzero. The finite factor is a
finite product of inverses of entire functions that do not vanish at i by hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_mo_482705.main := by
  intro i types multiplicity _ htypes arch
  have G : ∀ (F g : ℂ → ℂ), MeromorphicAt F (i : ℂ) → AnalyticAt ℂ g (i : ℂ) →
      g (i : ℂ) ≠ 0 →
      meromorphicOrderAt (fun s => F s * g s) (i : ℂ) = meromorphicOrderAt F (i : ℂ) := by
    intro F g hF hg hne
    have h0 : meromorphicOrderAt g (i : ℂ) = 0 := by
      rw [hg.meromorphicOrderAt_eq, hg.analyticOrderAt_eq_zero.mpr hne]
      simp
    show meromorphicOrderAt (F * g) (i : ℂ) = _
    rw [meromorphicOrderAt_mul hF hg.meromorphicAt, h0, add_zero]
  have hG : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ Complex.Gammaℂ z ∧ Complex.Gammaℂ z ≠ 0 := by
    intro z hz
    have hne : Complex.Gammaℂ z ≠ 0 := by
      rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
      exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz)
        (Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith))
    refine ⟨?_, hne⟩
    have h := (Complex.differentiable_Gammaℂ_inv.analyticAt z).inv (inv_ne_zero hne)
    have e : (fun s => (Complex.Gammaℂ s)⁻¹)⁻¹ = Complex.Gammaℂ := by
      funext s
      simp
    rwa [e] at h
  have hre : ∀ a ∈ types, 0 < ((i : ℂ) - ((min a.1 a.2 : ℕ) : ℂ)).re := by
    intro a ha
    have h1 := htypes a ha
    have hc : min a.1 a.2 + 1 ≤ i := by omega
    have hc' : ((min a.1 a.2 : ℕ) : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hc
    rw [Complex.sub_re, Complex.natCast_re, Complex.natCast_re]
    linarith
  have harch : AnalyticAt ℂ arch (i : ℂ) := by
    show AnalyticAt ℂ (fun s => ∏ a ∈ types,
      (Complex.Gammaℂ (s - ((min a.1 a.2 : ℕ) : ℂ))) ^ multiplicity a) (i : ℂ)
    refine Finset.analyticAt_fun_prod _ (fun a ha => ?_)
    exact ((hG _ (hre a ha)).1.comp
      (f := fun s : ℂ => s - ((min a.1 a.2 : ℕ) : ℂ))
      (analyticAt_id.sub analyticAt_const)).pow _
  have harch0 : arch (i : ℂ) ≠ 0 := by
    show ∏ a ∈ types, (Complex.Gammaℂ ((i : ℂ) - ((min a.1 a.2 : ℕ) : ℂ))) ^ multiplicity a ≠ 0
    exact Finset.prod_ne_zero_iff.mpr (fun a ha => pow_ne_zero _ (hG _ (hre a ha)).2)
  refine ⟨harch, harch0, fun F hF => G F arch hF harch harch0, ?_⟩
  intro m norm denominator _ hden bad
  have hbad : AnalyticAt ℂ bad (i : ℂ) := by
    show AnalyticAt ℂ (fun s => ∏ j : Fin m, ((denominator j).eval
      (Complex.exp (-s * ((Real.log (norm j : ℝ)) : ℂ))))⁻¹) (i : ℂ)
    refine Finset.analyticAt_fun_prod _ (fun j _ => ?_)
    have hd : Differentiable ℂ (fun s : ℂ => (denominator j).eval
        (Complex.exp (-s * ((Real.log (norm j : ℝ)) : ℂ)))) := by
      fun_prop
    exact (hd.analyticAt (i : ℂ)).inv (hden j)
  have hbad0 : bad (i : ℂ) ≠ 0 := by
    show ∏ j : Fin m, ((denominator j).eval
      (Complex.exp (-(i : ℂ) * ((Real.log (norm j : ℝ)) : ℂ))))⁻¹ ≠ 0
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => inv_ne_zero (hden j))
  refine ⟨hbad, hbad0, fun F hF => ?_⟩
  exact (G (fun s => F s * bad s) arch (hF.mul hbad.meromorphicAt) harch harch0).trans
    (G F bad hF hbad hbad0)
