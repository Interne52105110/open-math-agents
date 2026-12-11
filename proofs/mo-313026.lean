import OMAStatements.S_mo_313026
import Mathlib

/-!
Céa and Aubin–Nitsche. Galerkin orthogonality: grad (u - uh) is orthogonal to grad v for
every discrete v with zero Dirichlet trace. The energy estimate is Pythagoras applied to
u - w = (u - uh) + (uh - w). For the L² estimate, apply the dual problem to
q = val (u - uh - lift): ‖q‖² = ⟨grad (u - uh), grad (z - zh)⟩ - ⟨grad lift, grad z⟩,
then Cauchy–Schwarz and the two dual bounds, and the triangle inequality for lift.
-/

theorem OMA.solution : type_of% @OMA.S_mo_313026.main := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ val grad D _ S _ _ _ _ _ u uh hu huhS huh hweak hgal
    mesh C K hmesh hC hK hdual w hwS hw lift hlift
  have hgo : ∀ v ∈ S, D v = 0 → inner ℝ (grad (u - uh)) (grad v) = 0 := by
    intro v hv hv0
    rw [map_sub, inner_sub_left, hweak v hv0, hgal v hv hv0, sub_self]
  have hd : inner ℝ (grad (u - uh)) (grad (uh - w)) = 0 :=
    hgo _ (S.sub_mem huhS hwS) (by rw [map_sub, huh, hw, sub_self])
  have hsplit : grad (u - w) = grad (u - uh) + grad (uh - w) := by
    rw [← map_add, sub_add_sub_cancel]
  have hsq : ‖grad (u - uh)‖ ^ 2 ≤ ‖grad (u - w)‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, hd]
    linarith [sq_nonneg ‖grad (uh - w)‖]
  have hE : ‖grad (u - uh)‖ ≤ ‖grad (u - w)‖ := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [norm_nonneg (grad (u - w))]
  refine ⟨hE, ?_⟩
  have he0 : D (u - uh - lift) = 0 := by
    rw [map_sub, map_sub, hu, huh, hlift, sub_self]
  obtain ⟨z, -, hzd, hzK, zh, hzhS, hzh0, hzh⟩ := hdual (val (u - uh - lift))
  have h1 : inner ℝ (grad (u - uh) - grad lift) (grad z) = ‖val (u - uh - lift)‖ ^ 2 := by
    rw [← map_sub, hzd _ he0, real_inner_self_eq_norm_sq]
  have h2 : inner ℝ (grad (u - uh)) (grad zh) = 0 := hgo zh hzhS hzh0
  rw [map_sub] at hzh
  have hEq : ‖val (u - uh - lift)‖ ^ 2 =
      inner ℝ (grad (u - uh)) (grad z - grad zh) - inner ℝ (grad lift) (grad z) := by
    rw [inner_sub_right, h2, sub_zero, ← h1, inner_sub_left]
  have b1 : inner ℝ (grad (u - uh)) (grad z - grad zh) ≤
      ‖grad (u - uh)‖ * ‖grad z - grad zh‖ := real_inner_le_norm _ _
  have b1' : ‖grad (u - uh)‖ * ‖grad z - grad zh‖ ≤
      ‖grad (u - uh)‖ * (C * mesh * ‖val (u - uh - lift)‖) :=
    mul_le_mul_of_nonneg_left hzh (norm_nonneg _)
  have b2 : -inner ℝ (grad lift) (grad z) ≤ ‖grad lift‖ * ‖grad z‖ := by
    have h3 := real_inner_le_norm (-grad lift) (grad z)
    rw [inner_neg_left, norm_neg] at h3
    exact h3
  have b2' : ‖grad lift‖ * ‖grad z‖ ≤ ‖grad lift‖ * (K * ‖val (u - uh - lift)‖) :=
    mul_le_mul_of_nonneg_left hzK (norm_nonneg _)
  have hq : ‖val (u - uh - lift)‖ ≤ ‖grad (u - uh)‖ * (C * mesh) + K * ‖grad lift‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (val (u - uh - lift))) with h0 | hpos
    · rw [← h0]
      exact add_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg hC hmesh.le))
        (mul_nonneg hK (norm_nonneg _))
    · apply le_of_mul_le_mul_right _ hpos
      nlinarith [b1, b1', b2, b2', hEq]
  have hv : val (u - uh) = val (u - uh - lift) + val lift := by
    rw [← map_add, sub_add_cancel]
  have hn : ‖val (u - uh)‖ ≤ ‖val (u - uh - lift)‖ + ‖val lift‖ := by
    rw [hv]
    exact norm_add_le _ _
  have hm : C * mesh * ‖grad (u - uh)‖ ≤ C * mesh * ‖grad (u - w)‖ :=
    mul_le_mul_of_nonneg_left hE (mul_nonneg hC hmesh.le)
  linarith
