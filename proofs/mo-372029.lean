import OMAStatements.S_mo_372029
import Mathlib

/-!
Since `w k > 0`, `w k ^ (2 t) * c k ^ 2 = (w k ^ t * c k) ^ 2`, so the norm is the Euclidean
norm of the weighted vector `k ↦ w k ^ t * c k`. Definiteness and homogeneity are direct;
the triangle inequality and the interpolation inequality follow from Cauchy-Schwarz
(`Real.sum_mul_le_sqrt_mul_sqrt`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_372029.main := by
  intro N w hw s
  have hN : ∀ (t : ℝ) (c : Fin N → ℝ), OMA.S_mo_372029.homSobolevNorm w t c =
      Real.sqrt (∑ k, (w k ^ t * c k) ^ 2) := by
    intro t c
    unfold OMA.S_mo_372029.homSobolevNorm
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [two_mul, Real.rpow_add (hw k)]; ring
  have hnn : ∀ (t : ℝ) (c : Fin N → ℝ), 0 ≤ ∑ k, (w k ^ t * c k) ^ 2 :=
    fun t c => Finset.sum_nonneg fun k _ => sq_nonneg _
  refine ⟨fun c => ?_, fun a c => ?_, fun c d => ?_, fun s₁ s₂ c => ?_⟩
  · rw [hN, Real.sqrt_eq_zero (hnn s c),
      Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _]
    constructor
    · intro h
      funext k
      have h1 := (pow_eq_zero_iff two_ne_zero).mp (h k (Finset.mem_univ k))
      exact (mul_eq_zero.mp h1).resolve_left (Real.rpow_pos_of_pos (hw k) s).ne'
    · rintro rfl k _
      simp
  · rw [hN, hN]
    have e : ∑ k, (w k ^ s * (a • c) k) ^ 2 = a ^ 2 * ∑ k, (w k ^ s * c k) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  · rw [hN, hN, hN, Real.sqrt_le_left (by positivity)]
    have e : ∑ k, (w k ^ s * (c + d) k) ^ 2 = ∑ k, (w k ^ s * c k) ^ 2 +
        2 * ∑ k, (w k ^ s * c k) * (w k ^ s * d k) + ∑ k, (w k ^ s * d k) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [Pi.add_apply]; ring
    have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => w k ^ s * c k)
      (fun k => w k ^ s * d k)
    rw [e]
    nlinarith [Real.sq_sqrt (hnn s c), Real.sq_sqrt (hnn s d)]
  · rw [hN, hN, hN, Real.sq_sqrt (hnn _ c)]
    have e : ∑ k, (w k ^ ((s₁ + s₂) / 2) * c k) ^ 2 =
        ∑ k, (w k ^ s₁ * c k) * (w k ^ s₂ * c k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, sq (w k ^ ((s₁ + s₂) / 2)), ← Real.rpow_add (hw k), add_halves,
        Real.rpow_add (hw k)]
      ring
    rw [e]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
