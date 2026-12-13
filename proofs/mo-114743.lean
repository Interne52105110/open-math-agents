import OMAStatements.S_mo_114743
import Mathlib

/-!
Rescale a witness so that the difference operator anticommutes with a
unit norm Weyl operator. Estimate its commutator after subtracting the
identity. The resulting separation contradicts continuity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_114743.main := by
  intro V _ _ σ _ hs sk A _ _ _ W h0 hn hw
  have he (t : ℝ) : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
    rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have mulnorm (x y : V) : ‖W x * W y‖ = 1 := by
    rw [hw, norm_smul, he, hn, one_mul]
  have sep (f g : V) (h : ∃ v, σ (f - g) v ≠ 0) : 1 ≤ ‖W f - W g‖ := by
    obtain ⟨v, hv⟩ := h
    let x := f - g
    let y := (Real.pi / 2 / σ v x) • v
    have hne : σ v x ≠ 0 := by rw [sk x v]; exact neg_ne_zero.mpr hv
    have hy : σ y x = Real.pi / 2 := by
      unfold y
      rw [hs, div_mul_cancel₀ _ hne]
    have hx : σ x y = -(Real.pi / 2) := by rw [sk y x, hy]
    have anti : W x * W y = -(W y * W x) := by
      rw [hw, hw, hx, hy, add_comm y x]
      push_cast
      rw [show -Complex.I * -(Real.pi / 2 : ℂ) = Real.pi / 2 * Complex.I by ring,
        show -Complex.I * (Real.pi / 2 : ℂ) = -Real.pi / 2 * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I, Complex.exp_neg_pi_div_two_mul_I, neg_smul, neg_neg]
    let U := W f * W (-g)
    have au : U * W y = -(W y * U) := by
      unfold U
      rw [hw f, ← sub_eq_add_neg, smul_mul_assoc, mul_smul_comm, anti, smul_neg]
    have hu : ‖W y * U‖ = 1 := by
      unfold U
      rw [hw f, mul_smul_comm, norm_smul, he, mulnorm, one_mul]
    have gg : W g * W (-g) = 1 := by
      have hgg : σ g g = 0 := by linarith [sk g g]
      rw [hw, sk (-g) g, ← neg_one_smul ℝ g, hs, hgg,
        neg_one_smul ℝ g, add_neg_cancel, h0]
      simp
    have hb : ‖U - 1‖ ≤ ‖W f - W g‖ := by
      have hh := norm_mul_le (W f - W g) (W (-g))
      rw [sub_mul, gg, hn, mul_one] at hh
      exact hh
    have hcomm : (U - 1) * W y - W y * (U - 1) = -(2 : ℝ) • (W y * U) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, au, neg_smul, two_smul]
      abel
    have hh := norm_sub_le ((U - 1) * W y) (W y * (U - 1))
    rw [hcomm, norm_smul, hu, Real.norm_eq_abs] at hh
    norm_num at hh
    have h₁ := norm_mul_le (U - 1) (W y)
    have h₂ := norm_mul_le (W y) (U - 1)
    rw [hn, mul_one] at h₁
    rw [hn, one_mul] at h₂
    linarith
  constructor
  · intro f g h
    exact ⟨sep f g h, (norm_sub_le _ _).trans (by rw [hn, hn]; norm_num)⟩
  · intro α f hα h hc
    obtain ⟨δ, hd, he'⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
    obtain ⟨a, ha, hwit⟩ := h δ hd
    have hh := he' (x := a) (by simpa [Real.dist_eq] using ha)
    rw [dist_eq_norm, hα] at hh
    exact (sep _ _ hwit).not_gt hh
