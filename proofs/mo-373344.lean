import OMAStatements.S_mo_373344
import Mathlib

/-!
Take H p = p - sin p and the flow F t (q, p) = (q + t (1 - cos p), p) of its Hamiltonian
vector field. The points (0, 2 π k) are fixed by the flow, so they all lie in the chord
endpoint set, which is therefore unbounded; their action is -2 π k (the integrand is the
constant -H (2 π k)), so the set of action values is unbounded too.
-/

theorem OMA.solution : type_of% @OMA.S_mo_373344.main := by
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ → ℝ, H = fun p => p - Real.sin p := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ × ℝ → ℝ × ℝ,
      F = fun t x => (x.1 + t * (1 - Real.cos x.2), x.2) := ⟨_, rfl⟩
  have hH : ∀ p, deriv H p = 1 - Real.cos p := by
    intro p
    rw [hHdef]
    exact ((hasDerivAt_id' p).sub (Real.hasDerivAt_sin p)).deriv
  have hsin : ∀ k : ℕ, Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    intro k
    have : (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [this, Real.sin_nat_mul_pi]
  have hFP : ∀ (k : ℕ) (t : ℝ), F t ((0 : ℝ), (k : ℝ) * (2 * Real.pi)) =
      ((0 : ℝ), (k : ℝ) * (2 * Real.pi)) := by
    intro k t
    rw [hFdef]
    show ((0 : ℝ) + t * (1 - Real.cos ((k : ℝ) * (2 * Real.pi))), (k : ℝ) * (2 * Real.pi)) = _
    rw [Real.cos_nat_mul_two_pi, sub_self, mul_zero, add_zero]
  have hmem : ∀ k : ℕ, ((0 : ℝ), (k : ℝ) * (2 * Real.pi)) ∈ OMA.S_mo_373344.ends F :=
    fun k => ⟨⟨_, rfl, hFP k 1⟩, rfl⟩
  have hact : ∀ k : ℕ, OMA.S_mo_373344.action H F ((0 : ℝ), (k : ℝ) * (2 * Real.pi)) =
      -((k : ℝ) * (2 * Real.pi)) := by
    intro k
    simp [OMA.S_mo_373344.action, hFP, hHdef, hsin]
  have hunb : ∀ R : ℝ, ∃ k : ℕ, R < (k : ℝ) * (2 * Real.pi) := by
    intro R
    obtain ⟨k, hk⟩ := exists_nat_gt R
    refine ⟨k, ?_⟩
    nlinarith [Real.pi_gt_three, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨H, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hHdef]
    fun_prop
  · rw [hFdef]
    fun_prop
  · intro x
    rw [hFdef]
    simp
  · intro s t x
    rw [hFdef]
    refine Prod.ext ?_ rfl
    show x.1 + (s + t) * (1 - Real.cos x.2) =
      (x.1 + t * (1 - Real.cos x.2)) + s * (1 - Real.cos x.2)
    ring
  · intro t x
    have hx : (F t x).2 = x.2 := by rw [hFdef]
    rw [hx, hH]
    have := (((hasDerivAt_id t).mul_const (1 - Real.cos x.2)).const_add x.1).prodMk
      (hasDerivAt_const t x.2)
    rw [one_mul] at this
    rw [hFdef]
    exact this
  · intro hc
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hc.isBounded
    obtain ⟨k, hk⟩ := hunb R
    have h2 : ‖(k : ℝ) * (2 * Real.pi)‖ ≤ R :=
      (norm_snd_le ((0 : ℝ), (k : ℝ) * (2 * Real.pi))).trans (hR _ (hmem k))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h2
    linarith
  · intro hc
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hc.isBounded
    obtain ⟨k, hk⟩ := hunb R
    have h2 := hR (-((k : ℝ) * (2 * Real.pi))) ⟨_, hmem k, hact k⟩
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h2
    linarith
