import OMAStatements.S_mo_439337
import Mathlib

/-!
The solid tube is contained in the distance tube. Conversely, if `p` is within `c` of the curve,
the squared distance `t ↦ ‖p - γ t‖ ^ 2` is continuous and 1-periodic, so it attains a global
minimum at some `t₁` (minimise on `[0, 1]`). There its derivative `2 ⟪p - γ t₁, -γ' t₁⟫` vanishes,
and the distance at `t₁` is at most the one at the original parameter, hence at most `c`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439337.main := by
  intro γ γ' c _ hper hγ
  ext p
  simp only [OMA.S_mo_439337.solidTube, OMA.S_mo_439337.distanceTube, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, _⟩
    exact ⟨t, ht⟩
  · rintro ⟨t₀, ht₀⟩
    have hder : ∀ t, HasDerivAt (fun s => ‖p - γ s‖ ^ 2)
        (2 * inner ℝ (p - γ t) (0 - γ' t)) t := fun t =>
      ((hasDerivAt_const t p).sub (hγ t)).norm_sq
    have hcont : Continuous (fun s => ‖p - γ s‖ ^ 2) :=
      continuous_iff_continuousAt.2 fun t => (hder t).continuousAt
    obtain ⟨t₁, -, hmin⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (zero_le_one' ℝ)) hcont.continuousOn
    have hglob : ∀ t, ‖p - γ t₁‖ ^ 2 ≤ ‖p - γ t‖ ^ 2 := by
      intro t
      have e : γ (t - (⌊t⌋ : ℝ) * 1) = γ t := hper.sub_int_mul_eq ⌊t⌋
      have hm : t - (⌊t⌋ : ℝ) * 1 ∈ Set.Icc (0 : ℝ) 1 := by
        rw [mul_one]
        exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      have h2 : ‖p - γ t₁‖ ^ 2 ≤ ‖p - γ (t - (⌊t⌋ : ℝ) * 1)‖ ^ 2 := hmin hm
      rw [e] at h2
      exact h2
    have hloc : IsLocalMin (fun s => ‖p - γ s‖ ^ 2) t₁ := Filter.Eventually.of_forall hglob
    have h0 := hloc.hasDerivAt_eq_zero (hder t₁)
    rw [zero_sub, inner_neg_right] at h0
    have h2 := hglob t₀
    rw [dist_eq_norm] at ht₀
    refine ⟨t₁, ?_, by linarith⟩
    rw [dist_eq_norm]
    exact ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2).trans ht₀
