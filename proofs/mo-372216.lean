import OMAStatements.S_mo_372216
import Mathlib

/-!
Leibniz formula: `det (J t) = ∑ σ, sign σ * ∏ i, J t (σ i) i`. Differentiate each product at `0`
with the product rule. Since `J 0 = 1`, a product over all `j ≠ i` vanishes unless `σ = 1`, so
`(det ∘ J)'(0) = ∑ i, DZ i i = trace DZ`. The product rule for `(σ ∘ φ) / σ x * det J` finishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_372216.main := by
  intro n sg φ x dσ J DZ hsx hφ0 hsg hJ0 hJ
  have hv : ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∑ i, (∏ j ∈ Finset.univ.erase i, J 0 (σ j) j) • DZ (σ i) i =
      Matrix.trace DZ := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp [Matrix.trace, hJ0]
    · intro σ _ hσ
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
      have hex : ∃ j ∈ Finset.univ.erase i, σ j ≠ j := by
        obtain ⟨k, hk⟩ : ∃ k, σ k ≠ k := by
          by_contra hcon
          rw [not_exists] at hcon
          exact hσ (Equiv.ext fun k => not_not.1 (hcon k))
        by_cases hki : k = i
        · rw [hki] at hk
          exact ⟨σ i, Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩, fun h => hk (σ.injective h)⟩
        · exact ⟨k, Finset.mem_erase.2 ⟨hki, Finset.mem_univ _⟩, hk⟩
      obtain ⟨j, hj, hj'⟩ := hex
      rw [Finset.prod_eq_zero hj (by rw [hJ0]; exact Matrix.one_apply_ne hj'), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have H := HasDerivAt.fun_sum (u := Finset.univ) (fun (σ : Equiv.Perm (Fin n)) _ =>
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hJ (σ i) i)).const_mul
      ((Equiv.Perm.sign σ : ℤ) : ℝ))
  have hf : (fun t => (J t).det) = fun t => ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, J t (σ i) i :=
    funext fun t => Matrix.det_apply' (J t)
  have hdet : HasDerivAt (fun t => (J t).det) (Matrix.trace DZ) 0 := by
    rw [hf]
    exact H.congr_deriv hv
  have H2 := (hsg.div_const (sg x)).mul hdet
  have e : dσ / sg x * (J 0).det + sg (φ 0) / sg x * Matrix.trace DZ =
      (dσ + sg x * Matrix.trace DZ) / sg x := by
    rw [hJ0, Matrix.det_one, hφ0, mul_one, div_self hsx, one_mul, add_div,
      mul_div_cancel_left₀ _ hsx]
  exact H2.congr_deriv e
