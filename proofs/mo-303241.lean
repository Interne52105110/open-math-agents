import OMAStatements.S_mo_303241
import Mathlib

/-!
Part 1 is a direct algebraic identity. For part 2, taking `v = e1` gives `D_{e1} f = 0` on `U`,
and taking `v = e0 + x1 e2` gives `D_{e0} f + x1 D_{e2} f + x2 f = 0` on `U`. Differentiating these
identities (both hold on the open set `U`) and using the symmetry of the second derivative of the
`C²` function `f`, one gets first `D_{e2} f = 0` on `U` and then `f = 0` on `U`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_303241.main := by
  refine ⟨fun x u v hu hv => ?_, fun U hU f hf h => ?_⟩
  · unfold OMA.S_mo_303241.alpha at hu hv
    unfold OMA.S_mo_303241.Omega
    linear_combination v 0 * hu - u 0 * hv
  · have hfa : ∀ y ∈ U, ContDiffAt ℝ 2 f y := fun y hy => hf.contDiffAt (hU.mem_nhds hy)
    have hsym : ∀ y ∈ U, ∀ v w : OMA.S_mo_303241.V,
        fderiv ℝ (fderiv ℝ f) y v w = fderiv ℝ (fderiv ℝ f) y w v :=
      fun y hy => (hfa y hy).isSymmSndFDerivAt (by simp)
    have hF : ∀ y ∈ U, HasFDerivAt f (fderiv ℝ f y) y := fun y hy =>
      ((hfa y hy).differentiableAt (by norm_num)).hasFDerivAt
    have hD : ∀ y ∈ U, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y := fun y hy =>
      (((hfa y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt
    have key : ∀ y ∈ U, ∀ (g : OMA.S_mo_303241.V → ℝ) (g' : OMA.S_mo_303241.V →L[ℝ] ℝ),
        HasFDerivAt g g' y → (∀ z ∈ U, g z = 0) → ∀ w, g' w = 0 := by
      intro y hy g g' hg hz w
      have h0 : HasFDerivAt g (0 : OMA.S_mo_303241.V →L[ℝ] ℝ) y :=
        (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU.mem_nhds hy) hz)
      simp [hg.unique h0]
    have hP := fun y (hy : y ∈ U) (v : OMA.S_mo_303241.V) =>
      (hD y hy).clm_apply (hasFDerivAt_const v y)
    have hB : ∀ y ∈ U, fderiv ℝ f y (Pi.single 1 1) = 0 := by
      intro y hy
      have := h y hy (Pi.single 1 1) (by simp [OMA.S_mo_303241.alpha])
      simpa [OMA.S_mo_303241.omega] using this
    have hA : ∀ y ∈ U, fderiv ℝ f y (Pi.single 0 1) + y 1 * fderiv ℝ f y (Pi.single 2 1)
        + y 2 * f y = 0 := by
      intro y hy
      have := h y hy (Pi.single 0 1 + y 1 • Pi.single 2 1) (by simp [OMA.S_mo_303241.alpha])
      simpa [OMA.S_mo_303241.omega] using this
    have hgA := fun y (hy : y ∈ U) =>
      ((hP y hy (Pi.single 0 1)).fun_add
        ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) y).fun_mul (hP y hy (Pi.single 2 1)))).fun_add
        ((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) y).fun_mul (hF y hy))
    have hB2 : ∀ y ∈ U, ∀ w, fderiv ℝ (fderiv ℝ f) y w (Pi.single 1 1) = 0 := by
      intro y hy w
      have := key y hy _ _ (hP y hy (Pi.single 1 1)) hB w
      simpa using this
    have hC : ∀ y ∈ U, fderiv ℝ f y (Pi.single 2 1) = 0 := by
      intro y hy
      have h1 := key y hy _ _ (hgA y hy) hA (Pi.single 1 1)
      simp at h1
      linear_combination h1 - hsym y hy (Pi.single 1 1) (Pi.single 0 1)
        - hB2 y hy (Pi.single 0 1) - y 1 * hsym y hy (Pi.single 1 1) (Pi.single 2 1)
        - y 1 * hB2 y hy (Pi.single 2 1) - y 2 * hB y hy
    intro x hx
    have hC2 : ∀ w, fderiv ℝ (fderiv ℝ f) x w (Pi.single 2 1) = 0 := by
      intro w
      have := key x hx _ _ (hP x hx (Pi.single 2 1)) hC w
      simpa using this
    have h2 := key x hx _ _ (hgA x hx) hA (Pi.single 2 1)
    simp at h2
    linear_combination h2 - hsym x hx (Pi.single 2 1) (Pi.single 0 1) - hC2 (Pi.single 0 1)
      - x 1 * hC2 (Pi.single 2 1) - x 2 * hC x hx
