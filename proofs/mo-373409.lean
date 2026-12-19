import OMAStatements.S_mo_373409
import Mathlib

/-!
The statement is false. Take `n = 0` and `α = Δ = 0`. The kernel is then identically `1`,
so `T φ = ∫ φ` and `(𝓕 T) ψ = ∫ 𝓕 ψ = ψ 0` by Fourier inversion. The statement asks for a
density `D` with `ψ 0 = ∫ D ψ` and `D ψ` integrable for every Schwartz `ψ`. Plug in bumps
`ψ_k` of radius `2 / (k + 2)` around `0`: `ψ_k 0 = 1`, while `D ψ_k → 0` pointwise
(`D 0 = 0`) under the integrable bound `|D ψ_0|`, so dominated convergence gives `1 = 0`.
-/

open FourierTransform MeasureTheory Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373409.main) := by
  intro H
  obtain ⟨a, b, c, h1, -⟩ := H 0
  obtain ⟨T, hT, hF⟩ := h1 0 0
  have hker : ∀ (ε : ℝ) (x : OMA.S_mo_373409.Spacetime 0),
      OMA.S_mo_373409.kernel 0 0 ε x = 1 := by
    intro ε x
    simp [OMA.S_mo_373409.kernel]
  have hTint : ∀ φ : SchwartzMap (OMA.S_mo_373409.Spacetime 0) ℂ, T φ = ∫ x, φ x := by
    intro φ
    have h := (hT φ).2
    simp only [hker, one_mul] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  have hinv : ∀ ψ : SchwartzMap (OMA.S_mo_373409.Spacetime 0) ℂ, ∫ x, (𝓕 ψ) x = ψ 0 := by
    intro ψ
    have h : (𝓕⁻ (𝓕 ψ)) 0 = ψ 0 := by rw [fourierInv_fourier_eq]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h
    simpa using h
  let D : OMA.S_mo_373409.Spacetime 0 → ℂ := fun ξ =>
    OMA.S_mo_373409.density 0 0 (a 0 0) (b 0 0) (c 0 0)
      (2 * Real.pi * OMA.S_mo_373409.time ξ)
      (2 * Real.pi * Real.sqrt (OMA.S_mo_373409.spatialSq ξ))
  have key : ∀ ψ : SchwartzMap (OMA.S_mo_373409.Spacetime 0) ℂ,
      Integrable (fun ξ => D ξ * ψ ξ) ∧ ψ 0 = ∫ ξ, D ξ * ψ ξ := by
    intro ψ
    have h := hF ψ
    dsimp only at h
    obtain ⟨hi, he⟩ := h
    refine ⟨hi, ?_⟩
    calc ψ 0 = ∫ x, (𝓕 ψ) x := (hinv ψ).symm
      _ = T (𝓕 ψ) := (hTint _).symm
      _ = (𝓕 T) ψ := rfl
      _ = ∫ ξ, D ξ * ψ ξ := he
  have hD0 : D 0 = 0 := by
    simp [D, OMA.S_mo_373409.density, OMA.S_mo_373409.step, OMA.S_mo_373409.time,
      OMA.S_mo_373409.spatialSq]
  have mk : ∀ r R : ℝ, 0 < r → r < R →
      ∃ ψ : SchwartzMap (OMA.S_mo_373409.Spacetime 0) ℂ, (∀ x, ‖ψ x‖ ≤ 1) ∧
        (∀ x, ‖x‖ ≤ r → ψ x = 1) ∧ (∀ x, R ≤ ‖x‖ → ψ x = 0) := by
    intro r R hr hrR
    let B : ContDiffBump (0 : OMA.S_mo_373409.Spacetime 0) := ⟨r, R, hr, hrR⟩
    have h2 : HasCompactSupport (Complex.ofRealCLM ∘ B) := B.hasCompactSupport.comp_left rfl
    refine ⟨h2.toSchwartzMap (Complex.ofRealCLM.contDiff.comp B.contDiff), ?_, ?_, ?_⟩
    · intro x
      show ‖Complex.ofRealCLM (B x)‖ ≤ 1
      rw [Complex.ofRealCLM_apply, Complex.norm_of_nonneg B.nonneg]
      exact B.le_one
    · intro x hx
      show Complex.ofRealCLM (B x) = 1
      rw [Complex.ofRealCLM_apply, B.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx),
        Complex.ofReal_one]
    · intro x hx
      show Complex.ofRealCLM (B x) = 0
      rw [Complex.ofRealCLM_apply, B.zero_of_le_dist (by rwa [dist_zero_right]),
        Complex.ofReal_zero]
  obtain ⟨ψ0, -, hψ0b, -⟩ := mk 1 2 one_pos one_lt_two
  have hr : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 2) := fun k => by positivity
  have hrR : ∀ k : ℕ, 1 / ((k : ℝ) + 2) < 2 / ((k : ℝ) + 2) := fun k => by
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    norm_num
  choose ψ hψ1 hψ2 hψ3 using fun k : ℕ => mk _ _ (hr k) (hrR k)
  have hone : (fun k => ∫ ξ, D ξ * ψ k ξ) = fun _ => (1 : ℂ) := by
    funext k
    exact (key (ψ k)).2.symm.trans (hψ2 k 0 (by rw [norm_zero]; exact (hr k).le))
  have hbound : ∀ k : ℕ, ∀ᵐ ξ ∂(volume : Measure (OMA.S_mo_373409.Spacetime 0)),
      ‖D ξ * ψ k ξ‖ ≤ ‖D ξ * ψ0 ξ‖ := by
    intro k
    refine Filter.Eventually.of_forall (fun ξ => ?_)
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hξ : ‖ξ‖ ≤ 1
    · rw [hψ0b ξ hξ, norm_one]
      exact hψ1 k ξ
    · have hle : 2 / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        linarith
      rw [hψ3 k ξ (le_trans hle (le_of_lt (not_le.mp hξ))), norm_zero]
      exact norm_nonneg _
  have hlim : ∀ᵐ ξ ∂(volume : Measure (OMA.S_mo_373409.Spacetime 0)),
      Tendsto (fun k => D ξ * ψ k ξ) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall (fun ξ => ?_)
    by_cases h0 : ξ = 0
    · subst h0
      simp only [hD0, zero_mul]
      exact tendsto_const_nhds
    · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖ξ‖)
      apply tendsto_const_nhds.congr'
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨N, fun k hk => ?_⟩
      have hkN : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      have hle : 2 / ((k : ℝ) + 2) ≤ ‖ξ‖ := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hpos] at hN
        nlinarith [mul_le_mul_of_nonneg_left hkN hpos.le]
      show (0 : ℂ) = D ξ * ψ k ξ
      rw [hψ3 k ξ hle, mul_zero]
  have hT0 := tendsto_integral_of_dominated_convergence (F := fun k ξ => D ξ * ψ k ξ)
    (f := fun _ => (0 : ℂ)) (fun ξ => ‖D ξ * ψ0 ξ‖)
    (fun k => (key (ψ k)).1.aestronglyMeasurable) (key ψ0).1.norm hbound hlim
  rw [hone, integral_zero] at hT0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hT0)
