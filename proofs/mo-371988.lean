import OMAStatements.S_mo_371988
import Mathlib

/-!
Chain rule twice. The first derivative of `y ↦ f (A y + b)` is `y ↦ (fderiv f (A y + b)).comp A`;
differentiating again and composing on the right with the constant map `A` (a continuous linear
operation) gives `(D²f (A x + b) (A v)).comp A`, evaluated at `w`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371988.main := by
  intro m n f hf A b
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hinner : ∀ y, HasFDerivAt (fun y => A y + b) A y := fun y => A.hasFDerivAt.add_const b
  have h1 : fderiv ℝ (fun y => f (A y + b)) = fun y => (fderiv ℝ f (A y + b)).comp A := by
    funext y
    exact ((hfd (A y + b)).hasFDerivAt.comp y (hinner y)).fderiv
  refine ⟨hf.comp (A.contDiff.add contDiff_const), fun x v w => ?_⟩
  rw [h1]
  have h2 : HasFDerivAt (fun y => fderiv ℝ f (A y + b))
      ((fderiv ℝ (fderiv ℝ f) (A x + b)).comp A) x :=
    (hg (A x + b)).hasFDerivAt.comp x (hinner x)
  have h3 : HasFDerivAt (fun y => (fderiv ℝ f (A y + b)).comp A)
      (((ContinuousLinearMap.compL ℝ (Fin m → ℝ) (Fin n → ℝ) ℝ).flip A).comp
        ((fderiv ℝ (fderiv ℝ f) (A x + b)).comp A)) x :=
    ((ContinuousLinearMap.compL ℝ (Fin m → ℝ) (Fin n → ℝ) ℝ).flip A).hasFDerivAt.comp x h2
  rw [h3.fderiv]
  rfl
