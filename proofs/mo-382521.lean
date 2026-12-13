import OMAStatements.S_mo_382521
import Mathlib

/-!
Differentiate the complex inner product of a solution with itself.
Symmetry cancels the two terms. Apply the result to the difference for uniqueness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_382521.main := by
  intro E _ _ H hH
  have conserve (ψ : ℝ → E) (hψ : ∀ t, HasDerivAt ψ (-Complex.I • H (ψ t)) t)
      (t : ℝ) : ‖ψ t‖ = ‖ψ 0‖ := by
    have d (s : ℝ) : HasDerivAt (fun x => inner ℂ (ψ x) (ψ x)) 0 s := by
      have h := HasDerivAt.inner ℂ (hψ s) (hψ s)
      rw [inner_smul_right, inner_smul_left, hH, map_neg, Complex.conj_I] at h
      simpa using h
    have e := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
      (fun s => (d s).deriv) t 0
    simp only [inner_self_eq_norm_sq_to_K] at e
    have er : ‖ψ t‖ ^ 2 = ‖ψ 0‖ ^ 2 := by exact_mod_cast e
    nlinarith [norm_nonneg (ψ t), norm_nonneg (ψ 0)]
  refine ⟨conserve, ?_⟩
  intro f g hf hg h0 t
  have e := conserve (fun x => f x - g x) (fun s => by
    simpa only [map_sub, smul_sub] using! (hf s).sub (hg s)) t
  simpa [h0, sub_eq_zero] using e
