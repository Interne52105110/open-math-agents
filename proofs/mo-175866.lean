import OMAStatements.S_mo_175866
import Mathlib

/-!
If the covariance is l i * l j and some l j0 is nonzero, the row P i minus (l i / l j0) times the
row P j0 has squared length zero, so every row is a multiple of the row P j0. If all l i vanish,
every row has squared length zero. Conversely for P i k = a i * u k take l i = a i * sqrt (u . u).
The last claim is the identity (l i l j) (l k l j) / (l j l j) = l i l k.
-/

theorem OMA.solution : type_of% @OMA.S_mo_175866.main := by
  intro d n P
  have hcov : ∀ i j, OMA.S_mo_175866.covariance P i j = ∑ k, P i k * P j k := fun _ _ => rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨l, hl⟩
    by_cases hall : ∀ i, l i = 0
    · refine ⟨fun _ => 0, fun _ => 0, fun i k => ?_⟩
      show P i k = (0 : ℝ) * 0
      have h0 : ∑ k, P i k * P i k = 0 := by rw [← hcov, hl i i, hall i, mul_zero]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_self_nonneg (P i k))).mp h0 k (Finset.mem_univ k)
      rw [mul_zero]
      exact mul_self_eq_zero.mp h1
    · obtain ⟨j0, hj0⟩ := not_forall.mp hall
      refine ⟨fun i => l i / l j0, P j0, fun i k => ?_⟩
      show P i k = l i / l j0 * P j0 k
      have hc : l i / l j0 * l j0 = l i := div_mul_cancel₀ (l i) hj0
      have hS : ∑ k, (P i k - l i / l j0 * P j0 k) * (P i k - l i / l j0 * P j0 k)
          = OMA.S_mo_175866.covariance P i i
            - 2 * (l i / l j0) * OMA.S_mo_175866.covariance P i j0
            + (l i / l j0) ^ 2 * OMA.S_mo_175866.covariance P j0 j0 := by
        rw [hcov, hcov, hcov, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h0 : ∑ k, (P i k - l i / l j0 * P j0 k) * (P i k - l i / l j0 * P j0 k) = 0 := by
        rw [hS, hl i i, hl i j0, hl j0 j0]
        linear_combination (l i / l j0 * l j0 - l i) * hc
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_self_nonneg (P i k - l i / l j0 * P j0 k))).mp h0 k (Finset.mem_univ k)
      have h2 := mul_self_eq_zero.mp h1
      linarith
  · rintro ⟨a, u, hP⟩
    have hnn : 0 ≤ ∑ k, u k * u k := Finset.sum_nonneg fun k _ => mul_self_nonneg (u k)
    refine ⟨fun i => a i * Real.sqrt (∑ k, u k * u k), fun i j => ?_⟩
    show OMA.S_mo_175866.covariance P i j
      = a i * Real.sqrt (∑ k, u k * u k) * (a j * Real.sqrt (∑ k, u k * u k))
    have e1 : ∑ k, P i k * P j k = a i * a j * ∑ k, u k * u k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hP i k, hP j k]; ring
    rw [hcov, e1]
    have e2 := Real.mul_self_sqrt hnn
    linear_combination (-(a i * a j)) * e2
  · intro j hj hex i k
    obtain ⟨l, hl⟩ := hex
    have hs : Real.sqrt (OMA.S_mo_175866.covariance P j j)
        * Real.sqrt (OMA.S_mo_175866.covariance P j j)
        = OMA.S_mo_175866.covariance P j j := Real.mul_self_sqrt hj.le
    have hjj : l j * l j ≠ 0 := by
      rw [← hl j j]
      exact hj.ne'
    rw [div_mul_div_comm, hs, hl i k, hl i j, hl k j, hl j j, eq_div_iff hjj]
    ring
