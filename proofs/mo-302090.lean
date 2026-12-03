import OMAStatements.S_mo_302090
import Mathlib

/-!
Chain rule: the derivative of a ↦ f (x - L a) at θ is -(Df (x - L θ)) ∘ L, so the two signs cancel
in the product and the parameter form is the integral of a translate (by L θ) of the spatial
integrand; Lebesgue measure is translation invariant. The trace identity follows by applying this
with L = id to each basis vector and exchanging the finite sum with the integral.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_302090.main := by
  have key : ∀ (n m : ℕ) (f : OMA.S_mo_302090.E n → ℝ), Differentiable ℝ f →
      ∀ (L : OMA.S_mo_302090.E m →L[ℝ] OMA.S_mo_302090.E n) (θ u v : OMA.S_mo_302090.E m),
        OMA.S_mo_302090.parameterForm f L θ u v =
          OMA.S_mo_302090.spatialForm f (L u) (L v) := by
    intro n m f hf L θ u v
    have hC : ∀ (x : OMA.S_mo_302090.E n) (w : OMA.S_mo_302090.E m),
        fderiv ℝ (fun a => f (x - L a)) θ w = -(fderiv ℝ f (x - L θ) (L w)) := by
      intro x w
      have h : HasFDerivAt (fun a => f (x - L a)) ((fderiv ℝ f (x - L θ)).comp (-L)) θ :=
        (hf (x - L θ)).hasFDerivAt.comp θ (L.hasFDerivAt.const_sub x)
      rw [h.fderiv]
      simp
    unfold OMA.S_mo_302090.parameterForm OMA.S_mo_302090.spatialForm
    simp only [hC, neg_mul_neg]
    exact integral_sub_right_eq_self
      (fun y => fderiv ℝ f y (L u) * fderiv ℝ f y (L v) / f y) (L θ)
  refine ⟨key, fun n f hf b hint θ => ?_⟩
  have e : ∀ i, OMA.S_mo_302090.parameterForm f
      (ContinuousLinearMap.id ℝ (OMA.S_mo_302090.E n)) θ (b i) (b i) =
        ∫ x, (fderiv ℝ f x (b i)) ^ 2 / f x := by
    intro i
    rw [key n n f hf, OMA.S_mo_302090.spatialForm, ContinuousLinearMap.id_apply]
    simp only [sq]
  rw [Finset.sum_congr rfl (fun i _ => e i), ← integral_finsetSum _ (fun i _ => hint i)]
  simp only [Finset.sum_div]
