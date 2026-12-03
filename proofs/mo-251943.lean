import OMAStatements.S_mo_251943
import Mathlib

/-!
The statement is false: take f = 1. If a and b were smooth periodic functions with
b_x - a_y = 1, the divergence theorem on the unit square (applied to b and -a) would give
1 = (boundary terms), and the boundary terms cancel by periodicity, so 1 = 0.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251943.main) := by
  intro h
  obtain ⟨a, b, ha, hb, pa, pb, hab⟩ :=
    h (fun _ => 1) contDiff_const ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hda : Differentiable ℝ a := ha.differentiable (by simp)
  have hdb : Differentiable ℝ b := hb.differentiable (by simp)
  have hint : ∀ x, fderiv ℝ b x (1, 0) + (-fderiv ℝ a x) (0, 1) = 1 := by
    intro x
    show fderiv ℝ b x (1, 0) + -(fderiv ℝ a x (0, 1)) = 1
    have h2 : fderiv ℝ b x (1, 0) - fderiv ℝ a x (0, 1) = 1 := hab x
    linarith
  have ha1 : ∀ x : ℝ, a (x, 1) = a (x, 0) := by
    intro x
    have h1 := pa.2 x 0
    rwa [zero_add] at h1
  have hb1 : ∀ y : ℝ, b (1, y) = b (0, y) := by
    intro y
    have h1 := pb.1 0 y
    rwa [zero_add] at h1
  have Hi : MeasureTheory.IntegrableOn
      (fun x => fderiv ℝ b x (1, 0) + (fun p => -fderiv ℝ a p) x (0, 1))
      (Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) 1) := by
    simp only [hint]
    exact continuousOn_const.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have key := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt b (fun p => -a p)
    (fderiv ℝ b) (fun p => -fderiv ℝ a p) 0 0 1 1 hb.continuous.continuousOn
    ha.continuous.neg.continuousOn (fun x _ => (hdb x).hasFDerivAt)
    (fun x _ => (hda x).hasFDerivAt.neg) Hi
  simp only [hint, ha1, hb1, intervalIntegral.integral_const, sub_zero, one_smul, sub_self,
    zero_add] at key
  exact one_ne_zero key
