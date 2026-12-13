import OMAStatements.S_mo_443253
import Mathlib

/-!
A positive lower bound forces the kernel to vanish. Cauchy–Schwarz yields
the norm estimate, and the same kernel argument applies after perturbation.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_443253.main := by
  intro n A c hc ha
  have nn (v : Fin n → ℝ) : 0 ≤ dotProduct v v :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have aux (D : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) (hd : 0 < d)
      (h : ∀ v, d * dotProduct v v ≤ dotProduct v (D.mulVec v)) :
      Function.Injective D.mulVec ∧ IsUnit D.det := by
    have hi : Function.Injective D.mulVec := by
      intro x y he
      have hh := h (x - y)
      rw [Matrix.mulVec_sub, he, sub_self, dotProduct_zero] at hh
      have hz := le_antisymm hh (mul_nonneg hd.le (nn _))
      exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hd.ne'))
    exact ⟨hi, D.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hi)⟩
  obtain ⟨hi, hu⟩ := aux A c hc ha
  refine ⟨hi, hu, ?_, ?_⟩
  · intro v
    by_cases hv : v = 0
    · simp [hv]
    have hp : 0 < dotProduct v v :=
      lt_of_le_of_ne (nn v) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hp)
    rw [← mul_assoc, mul_comm _ c, mul_assoc, Real.mul_self_sqrt hp.le]
    refine (ha v).trans ?_
    simpa only [sq, dotProduct] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v (A.mulVec v)
  · intro B M δ hb hδ hsmall
    have h (v : Fin n → ℝ) : (c - δ * M) * dotProduct v v ≤
        dotProduct v ((A + δ • B).mulVec v) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith [ha v, mul_le_mul_of_nonneg_left (abs_le.mp (hb v)).1 hδ]
    exact ⟨h, (aux _ _ (sub_pos.mpr hsmall) h).2⟩
