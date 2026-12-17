import OMAStatements.S_mo_319082
import Mathlib

/-!
Integrate the absolute value twice and pull back by the only coordinate. Its second partial is Lipschitz. Smoothness up to time zero would make the absolute value differentiable at zero.
-/

open OMA.S_mo_319082 in
open scoped ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319082.main) := by
  intro h
  let P (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..x, f t
  have hp (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) : HasDerivAt (P f) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  let a : ℝ → ℝ := abs
  have ha : Continuous a := continuous_abs
  have h₁ : deriv (P a) = a := funext fun x => (hp a ha x).deriv
  have hc : ContDiff ℝ 1 (P a) := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hp a ha x).differentiableAt, h₁.symm ▸ ha⟩
  have h₂ : deriv (P (P a)) = P a := funext fun x => (hp _ hc.continuous x).deriv
  have hd : ContDiff ℝ 2 (P (P a)) := by
    refine contDiff_succ_iff_deriv (n := 1) |>.mpr
      ⟨fun x => (hp _ hc.continuous x).differentiableAt, by simp, ?_⟩
    rw [h₂]
    exact hc
  let L : Space 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let v : Space 1 := PiLp.single 2 0 1
  have hv : L v = 1 := by simp [L, v]
  have dp (f : ℝ → ℝ) (hf : Continuous f) :
      spatialPartial 0 (P f ∘ L) = f ∘ L := by
    funext x
    unfold spatialPartial
    rw [((hp f hf (L x)).comp_hasFDerivAt x L.hasFDerivAt).fderiv]
    change f (L x) * L v = f (L x)
    rw [hv, mul_one]
  have reg : HasInitialRegularity (1/2) (P (P a) ∘ L) := by
    refine ⟨hd.comp L.contDiff, fun x => ⟨1, zero_lt_one, ?_⟩⟩
    intro i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, dp _ hc.continuous, dp _ ha]
    have hl : LipschitzWith 1 a := by
      rw [show a = (norm : ℝ → ℝ) from funext fun x => (Real.norm_eq_abs x).symm]
      exact lipschitzWith_one_norm
    exact HolderOnWith.exists_holderOnWith_of_le
      ⟨_, (hl.comp L.lipschitz).lipschitzOnWith.holderOnWith⟩ (by norm_num) Metric.isBounded_ball
  obtain ⟨_, _, w, _, _, _, _, hw, he, _⟩ := h 1 (by decide) (1/2) (by norm_num)
    (by norm_num) _ reg
  have hs : ContDiff ℝ ∞ (P (P a)) := by
    have H := hw.comp_contDiff (f := fun t : ℝ => (t • v, (0 : ℝ)))
      (by fun_prop) (fun _ => ⟨Set.mem_univ _, Set.self_mem_Ici⟩)
    have eq : w ∘ (fun t : ℝ => (t • v, (0 : ℝ))) = P (P a) := by
      funext t
      simp [Function.comp, he, hv]
    rwa [eq] at H
  have H := (contDiff_infty_iff_deriv.mp hs).2
  rw [h₂] at H
  have H' := (contDiff_infty_iff_deriv.mp H).2
  rw [h₁] at H'
  exact not_differentiableAt_abs_zero ((contDiff_infty_iff_deriv.mp H').1 0)
