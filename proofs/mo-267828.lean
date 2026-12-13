import OMAStatements.S_mo_267828
import Mathlib

/-!
Transfer superlevel inequalities through the increasing logarithm. The heat kernel logarithm is a constant minus a positive multiple of a convex squared norm. Fixing a coordinate preserves convexity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_267828.main := by
  have level (E : Type) [AddCommGroup E] [Module ℝ E] (Ω : Set E) (K : E → ℝ)
      (hΩ : Convex ℝ Ω) (hp : ∀ x ∈ Ω, 0 < K x)
      (hl : ConcaveOn ℝ Ω (fun x => Real.log (K x))) (c : ℝ) :
      Convex ℝ {x ∈ Ω | c ≤ K x} := by
    by_cases hc : 0 < c
    · convert hl.convex_ge (Real.log c) using 1
      ext x
      exact and_congr_right fun hx => (Real.log_le_log_iff hc (hp x hx)).symm
    · have he : {x ∈ Ω | c ≤ K x} = Ω := by
        ext x
        exact ⟨fun h => h.1, fun h => ⟨h, (le_of_not_gt hc).trans (hp x h).le⟩⟩
      rwa [he]
  refine ⟨level, ?_⟩
  intro E _ _ d t ht H
  have hn : ConvexOn ℝ Set.univ (fun p : E × E => ‖p.1 - p.2‖) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb _
    change ‖(a • x.1 + b • y.1) - (a • x.2 + b • y.2)‖ ≤ _
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
      smul_eq_mul] using norm_add_le (a • (x.1 - x.2)) (b • (y.1 - y.2))
  let C := (4 * Real.pi * t) ^ (-(d : ℝ) / 2)
  have hc : 0 < C := by unfold C; positivity
  have hl : ConcaveOn ℝ Set.univ (fun p => Real.log (H p)) := by
    have eq : (fun p => Real.log (H p)) =
        fun p : E × E => (4*t)⁻¹ • (-(‖p.1 - p.2‖ ^ 2)) + Real.log C := by
      funext p
      change Real.log (C * Real.exp _) = _
      rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, smul_eq_mul]
      ring
    rw [eq]
    exact (((hn.pow (fun _ _ => norm_nonneg _) 2).neg.smul
      (show 0 ≤ (4*t)⁻¹ by positivity)).add_const _)
  have hh (c : ℝ) : Convex ℝ {p | c ≤ H p} := by
    simpa only [Set.mem_univ, true_and] using
      level _ _ H convex_univ (fun _ _ => mul_pos hc (Real.exp_pos _)) hl c
  refine ⟨hl, hh, ?_⟩
  intro y c x hx z hz a b ha hb hab
  have h := hh c (x := (x,y)) hx (y := (z,y)) hz ha hb hab
  change c ≤ H (a • x + b • z, a • y + b • y) at h
  rw [← add_smul, hab, one_smul] at h
  exact h
