import OMAStatements.S_mo_472626
import Mathlib

/-!
Put K in a closed ball of radius R and let r = max R 0 + 1, C = exp (a r^gamma). The growth
bounds make both weighted families bounded, so the suprema behave. Off K the restricted
difference equals f - g, so its weighted value is at most the restricted norm N. On K the
maximum modulus principle on the ball of radius r (whose frontier, the sphere of radius r,
misses K) bounds the norm of f - g by C N, and the weight there is at most 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_472626.main := by
  intro a γ ha hγ K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = max R 0 + 1 := ⟨_, rfl⟩
  have hR0 := le_max_left R 0
  have hR1 := le_max_right R 0
  have hr : 0 < r := by linarith
  refine ⟨Real.exp (a * r ^ γ), Real.exp_pos _, ?_⟩
  rintro f g hf hg ⟨cf, hcf, hf'⟩ ⟨cg, hcg, hg'⟩
  have hb : ∀ z, Real.exp (-(a * ‖z‖ ^ γ)) * ‖(f - g) z‖ ≤ cf + cg := by
    intro z
    have h1 : ‖(f - g) z‖ ≤ ‖f z‖ + ‖g z‖ := by
      rw [Pi.sub_apply]
      exact norm_sub_le _ _
    have h2 := hf' z
    have h3 := hg' z
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.exp_pos (a * ‖z‖ ^ γ)]
  have hres : ∀ z, z ∉ K → (OMA.S_mo_472626.restrictZero K f -
      OMA.S_mo_472626.restrictZero K g) z = (f - g) z := by
    intro z hz
    simp [OMA.S_mo_472626.restrictZero, hz]
  have hres0 : ∀ z, z ∈ K → (OMA.S_mo_472626.restrictZero K f -
      OMA.S_mo_472626.restrictZero K g) z = 0 := by
    intro z hz
    simp [OMA.S_mo_472626.restrictZero, hz]
  have bdd : BddAbove (Set.range fun z => Real.exp (-(a * ‖z‖ ^ γ)) *
      ‖(OMA.S_mo_472626.restrictZero K f - OMA.S_mo_472626.restrictZero K g) z‖) := by
    refine ⟨cf + cg, ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only
    by_cases hz : z ∈ K
    · rw [hres0 z hz, norm_zero, mul_zero]
      linarith
    · rw [hres z hz]
      exact hb z
  obtain ⟨N, hNdef⟩ : ∃ N, N = ⨆ z, Real.exp (-(a * ‖z‖ ^ γ)) *
      ‖(OMA.S_mo_472626.restrictZero K f - OMA.S_mo_472626.restrictZero K g) z‖ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hNdef]
    exact Real.iSup_nonneg (fun z => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hout : ∀ z, z ∉ K → Real.exp (-(a * ‖z‖ ^ γ)) * ‖(f - g) z‖ ≤ N := by
    intro z hz
    have := le_ciSup bdd z
    simp only [hres z hz] at this
    rw [hNdef]
    exact this
  have hC1 : 1 ≤ Real.exp (a * r ^ γ) := Real.one_le_exp (by positivity)
  unfold OMA.S_mo_472626.weightedNorm
  rw [← hNdef]
  apply ciSup_le
  intro z
  by_cases hz : z ∈ K
  · have hzr : ‖z‖ < r := by
      have := hR hz
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
    have hmax : ‖(f - g) z‖ ≤ Real.exp (a * r ^ γ) * N := by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := 0) (r := r))
        (hf.sub hg).diffContOnCl _ (subset_closure (mem_ball_zero_iff.mpr hzr))
      intro w hw
      rw [frontier_ball 0 hr.ne', mem_sphere_zero_iff_norm] at hw
      have hwK : w ∉ K := fun hwK => by
        have := hR hwK
        rw [Metric.mem_closedBall, dist_zero_right] at this
        linarith
      have := hout w hwK
      rw [hw, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at this
      exact this
    have hw1 : Real.exp (-(a * ‖z‖ ^ γ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact (mul_le_of_le_one_left (norm_nonneg _) hw1).trans hmax
  · exact (hout z hz).trans (le_mul_of_one_le_left hN0 hC1)
