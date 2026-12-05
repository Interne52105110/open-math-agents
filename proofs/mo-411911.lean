import OMAStatements.S_mo_411911
import Mathlib

/-!
The statement is false. On E = R take Omega = (-pi/2, pi/2), C = 1/4, phi = cos, mu = 3/4 and
psi x = cos (x/2). Then -phi'' - phi/4 = (3/4) phi, phi > 0 inside and phi = 0 at the two ends,
and -psi'' - psi/4 = 0. The sup of |psi| on Omega is 1 (attained at 0), while on the frontier
{-pi/2, pi/2} it is cos (pi/4) = sqrt 2 / 2 < 1.
-/

open Set Real in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411911.main) := by
  intro h
  have key : ∀ f f' f'' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) → (∀ x, HasDerivAt f' (f'' x) x) →
      ∀ x, (Laplacian.laplacian f) x = f'' x := by
    intro f f' f'' h1 h2 x
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
    have : deriv f = f' := funext fun y => (h1 y).deriv
    rw [this]
    exact (h2 x).deriv
  have l1 := key cos (fun x => -sin x) (fun x => -cos x) (fun x => hasDerivAt_cos x)
    (fun x => (hasDerivAt_sin x).neg)
  have l2 := key (fun x => cos (x / 2)) (fun x => -sin (x / 2) * (1 / 2))
    (fun x => -(cos (x / 2) * (1 / 2)) * (1 / 2))
    (fun x => ((hasDerivAt_id' x).div_const 2).cos)
    (fun x => ((hasDerivAt_id' x).div_const 2).sin.neg.mul_const (1 / 2))
  have hlt : -(π / 2) < π / 2 := by linarith [pi_pos]
  have h0 : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hψ : ContDiff ℝ ⊤ (fun x : ℝ => cos (x / 2)) :=
    contDiff_cos.comp (contDiff_id.div_const 2)
  have H := h ℝ (Ioo (-(π / 2)) (π / 2)) (fun _ => 1 / 4) cos (fun x => cos (x / 2)) (3 / 4)
    isOpen_Ioo (isConnected_Ioo hlt) (Metric.isBounded_Ioo _ _) contDiffOn_const
    (fun _ _ => by norm_num) contDiff_cos.contDiffOn continuous_cos.continuousOn
    (fun x hx => cos_pos_of_mem_Ioo hx)
    (by
      intro x hx
      rw [frontier_Ioo hlt] at hx
      rcases hx with rfl | rfl <;> simp)
    (by norm_num)
    (by
      intro x _
      simp only [l1]
      ring)
    (hψ.of_le le_top).contDiffOn hψ.continuous.continuousOn
    (by
      intro x _
      simp only [l2]
      ring)
  have hv : |cos (π / 2 / 2)| = √2 / 2 := by
    rw [div_div, show (2 : ℝ) * 2 = 4 by norm_num, cos_pi_div_four, abs_of_pos (by positivity)]
  have hv' : |cos (-(π / 2) / 2)| = √2 / 2 := by
    rw [neg_div, cos_neg, hv]
  rw [frontier_Ioo hlt, image_pair, hv, hv', pair_eq_singleton, csSup_singleton] at H
  have hb : ∀ y ∈ (fun x => |cos (x / 2)|) '' Ioo (-(π / 2)) (π / 2), y ≤ 1 := by
    rintro _ ⟨y, _, rfl⟩
    exact abs_cos_le_one _
  have hs : sSup ((fun x => |cos (x / 2)|) '' Ioo (-(π / 2)) (π / 2)) = 1 :=
    le_antisymm (csSup_le ⟨_, mem_image_of_mem _ h0⟩ hb)
      (le_csSup ⟨1, hb⟩ ⟨0, h0, by simp⟩)
  rw [hs] at H
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
