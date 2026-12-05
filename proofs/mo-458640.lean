import OMAStatements.S_mo_458640
import Mathlib

/-!
Maximum principle for the squared norm of the solution: it attains its maximum on the compact
closure; at a boundary point the solution vanishes, and at an interior point Fermat's theorem
combined with the coefficient hypothesis makes the positive definite quadratic form vanish.
-/

theorem OMA.solution : type_of% @OMA.S_mo_458640.main := by
  intro n m r Ω A B hΩ hc _ hLB f hf x hx
  obtain ⟨hcont, hdiff, hbd, heq⟩ := hf
  have hkc : ∀ k, ContinuousOn (fun y => f y k) (closure Ω) :=
    fun k => (continuous_apply k).comp_continuousOn hcont
  have hφc : ContinuousOn (fun y => ∑ k, f y k * f y k) (closure Ω) :=
    continuousOn_finsetSum Finset.univ fun k _ => (hkc k).mul (hkc k)
  obtain ⟨x₀, hx₀, hmax⟩ := hc.exists_isMaxOn ⟨x, hx⟩ hφc
  have h0 : f x₀ = 0 := by
    by_cases hin : x₀ ∈ Ω
    swap
    · exact hbd x₀ (by rw [hΩ.frontier_eq]; exact ⟨hx₀, hin⟩)
    have hfd : DifferentiableAt ℝ f x₀ := hdiff.differentiableAt (hΩ.mem_nhds hin)
    have hk : ∀ k, HasFDerivAt (fun y => f y k) (fderiv ℝ (fun y => f y k) x₀) x₀ :=
      fun k => (differentiableAt_pi.mp hfd k).hasFDerivAt
    have hloc : IsLocalMax (fun y => ∑ k, f y k * f y k) x₀ :=
      hmax.isLocalMax (Filter.mem_of_superset (hΩ.mem_nhds hin) subset_closure)
    have hD : HasFDerivAt (fun y => ∑ k, f y k * f y k)
        (∑ k, (f x₀ k • fderiv ℝ (fun y => f y k) x₀ + f x₀ k • fderiv ℝ (fun y => f y k) x₀))
        x₀ :=
      HasFDerivAt.fun_sum fun k _ => (hk k).mul (hk k)
    have hz := hloc.hasFDerivAt_eq_zero hD
    have E1 : ∀ j, ∑ k, f x₀ k * fderiv ℝ (fun y => f y k) x₀ (Pi.single j 1) = 0 := by
      intro j
      have h1 := congrArg (fun F : (Fin n → ℝ) →L[ℝ] ℝ => F (Pi.single j 1)) hz
      simp only [_root_.sum_apply, add_apply, smul_apply, smul_eq_mul, zero_apply] at h1
      rw [Finset.sum_add_distrib] at h1
      linarith
    obtain ⟨L, a, hLA, hpos⟩ := hLB x₀ hin
    have E2 : ∀ l, ∑ j, a j * fderiv ℝ (fun y => f y l) x₀ (Pi.single j 1) +
        ∑ k, (∑ i, L l i * B x₀ i k) * f x₀ k = 0 := by
      intro l
      have hs : ∑ i, L l i * ((∑ j, ∑ k, A x₀ i j k *
          fderiv ℝ (fun y => f y k) x₀ (Pi.single j 1)) + ∑ k, B x₀ i k * f x₀ k) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [heq x₀ hin i, mul_zero]
      have hr : ∑ i, L l i * ((∑ j, ∑ k, A x₀ i j k *
          fderiv ℝ (fun y => f y k) x₀ (Pi.single j 1)) + ∑ k, B x₀ i k * f x₀ k) =
          ∑ j, ∑ k, (∑ i, L l i * A x₀ i j k) * fderiv ℝ (fun y => f y k) x₀ (Pi.single j 1) +
          ∑ k, (∑ i, L l i * B x₀ i k) * f x₀ k := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      have hite : ∑ j, ∑ k, (∑ i, L l i * A x₀ i j k) *
          fderiv ℝ (fun y => f y k) x₀ (Pi.single j 1) =
          ∑ j, a j * fderiv ℝ (fun y => f y l) x₀ (Pi.single j 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [hLA]
      rw [hr, hite] at hs
      exact hs
    have h1 : ∑ l, f x₀ l * (∑ j, a j * fderiv ℝ (fun y => f y l) x₀ (Pi.single j 1) +
        ∑ k, (∑ i, L l i * B x₀ i k) * f x₀ k) = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [E2 l, mul_zero]
    have h2 : ∑ l, f x₀ l * (∑ j, a j * fderiv ℝ (fun y => f y l) x₀ (Pi.single j 1) +
        ∑ k, (∑ i, L l i * B x₀ i k) * f x₀ k) =
        ∑ j, a j * ∑ l, f x₀ l * fderiv ℝ (fun y => f y l) x₀ (Pi.single j 1) +
        ∑ l, ∑ k, f x₀ l * (∑ i, L l i * B x₀ i k) * f x₀ k := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2] at h1
    simp only [E1, mul_zero, Finset.sum_const_zero, zero_add] at h1
    by_contra hu
    have := hpos (f x₀) hu
    linarith
  have hle : (∑ k, f x k * f x k) ≤ ∑ k, f x₀ k * f x₀ k := hmax hx
  simp only [h0, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hle
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ f x k * f x k := fun k _ => mul_self_nonneg _
  funext k
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hle (Finset.sum_nonneg hnn)) k
      (Finset.mem_univ k))
