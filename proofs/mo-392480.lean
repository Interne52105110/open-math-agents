import OMAStatements.S_mo_392480
import Mathlib

/-!
(a) The truncated function X k * 1{M ≤ X k} lies between 0 and X k, so its integral is at most
the integral of X k. The bound on the integral of X k follows by induction: the integral of
X (k + 1) equals that of its conditional expectation, which is at most ρ ∫ X k + c.
(b) Dominated convergence along atTop with bound X k: for each ω the integrand vanishes as soon
as M > X k ω.
-/

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_392480.main := by
  intro Ω _ μ _ F X ρ c hρ hρ1 hc hX hmeas hint hce
  have hle : ∀ k (M : ℝ) ω, X k ω * (if M ≤ X k ω then (1 : ℝ) else 0) ≤ X k ω := by
    intro k M ω
    split_ifs
    · exact (mul_one _).le
    · exact (mul_zero _).le.trans (hX k ω)
  have hnn : ∀ k (M : ℝ) ω, 0 ≤ X k ω * (if M ≤ X k ω then (1 : ℝ) else 0) := by
    intro k M ω
    split_ifs
    · rw [mul_one]
      exact hX k ω
    · exact (mul_zero _).ge
  have hbound : ∀ k, ∫ ω, X k ω ∂μ ≤ ρ ^ k * (∫ ω, X 0 ω ∂μ) + c * (1 - ρ ^ k) / (1 - ρ) := by
    intro k
    induction k with
    | zero => exact le_of_eq (by ring)
    | succ k ih =>
      have hne : (1 - ρ) ≠ 0 := (sub_pos.mpr hρ1).ne'
      have hi : Integrable (fun ω => ρ * X k ω + c) μ :=
        ((hint k).const_mul ρ).add (integrable_const c)
      have h1 : ∫ ω, X (k + 1) ω ∂μ = ∫ ω, (μ[X (k + 1) | F k]) ω ∂μ :=
        (integral_condExp (F.le k)).symm
      have h2 : ∫ ω, (μ[X (k + 1) | F k]) ω ∂μ ≤ ∫ ω, (ρ * X k ω + c) ∂μ :=
        integral_mono_ae integrable_condExp hi (hce k)
      have h3 : ∫ ω, (ρ * X k ω + c) ∂μ = ρ * ∫ ω, X k ω ∂μ + c := by
        rw [integral_add ((hint k).const_mul ρ) (integrable_const c), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul]
      have h4 : ρ * (ρ ^ k * (∫ ω, X 0 ω ∂μ) + c * (1 - ρ ^ k) / (1 - ρ)) + c =
          ρ ^ (k + 1) * (∫ ω, X 0 ω ∂μ) + c * (1 - ρ ^ (k + 1)) / (1 - ρ) := by
        linear_combination (-c) * mul_inv_cancel₀ hne
      have h5 := mul_le_mul_of_nonneg_left ih hρ.le
      linarith
  refine ⟨fun k M _ => ⟨?_, hbound k⟩, fun k => ?_⟩
  · exact integral_mono_of_nonneg (ae_of_all _ fun ω => hnn k M ω) (hint k)
      (ae_of_all _ fun ω => hle k M ω)
  · have hXm : Measurable (X k) := (hmeas k).mono (F.le k) le_rfl
    have hind : ∀ M : ℝ, Measurable fun ω => if M ≤ X k ω then (1 : ℝ) else 0 := fun M =>
      Measurable.ite (measurableSet_le measurable_const hXm) measurable_const measurable_const
    have hmeasF : ∀ M : ℝ,
        AEStronglyMeasurable (fun ω => X k ω * (if M ≤ X k ω then (1 : ℝ) else 0)) μ :=
      fun M => (hXm.mul (hind M)).aestronglyMeasurable
    have hbnd : ∀ M : ℝ, ∀ᵐ ω ∂μ, ‖X k ω * (if M ≤ X k ω then (1 : ℝ) else 0)‖ ≤ X k ω :=
      fun M => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn k M ω)]
        exact hle k M ω
    have hlim : ∀ᵐ ω ∂μ, Tendsto (fun M : ℝ => X k ω * (if M ≤ X k ω then (1 : ℝ) else 0))
        atTop (𝓝 0) := ae_of_all _ fun ω =>
      tendsto_const_nhds.congr' ((eventually_gt_atTop (X k ω)).mono fun M hM => by
        show (0 : ℝ) = X k ω * (if M ≤ X k ω then (1 : ℝ) else 0)
        rw [if_neg (not_le.mpr hM), mul_zero])
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (F := fun (M : ℝ) ω => X k ω * (if M ≤ X k ω then (1 : ℝ) else 0)) (f := fun _ => (0 : ℝ))
      (X k) (Eventually.of_forall hmeasF) (Eventually.of_forall hbnd) (hint k) hlim
    rw [integral_zero] at h
    exact h
