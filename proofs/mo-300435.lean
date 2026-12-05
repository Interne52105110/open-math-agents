import OMAStatements.S_mo_300435
import Mathlib

/-!
For x with x ^ n = 1 we have conj x = x ^ (n - 1). So the element
β = ∑ a_i (ζ ^ (n - 1)) ^ i of ℚ(ζ) has image conj α = α in ℂ, hence β = α. Applying σ,
with c = σ ζ (again c ^ n = 1), the image of σ β = σ α is conj (∑ a_i c ^ i) = conj (σ α),
so σ α is real. Every n-th root of unity is exp (2 π i j / n) with j < n, and the real
parts of the sums are the cosine sums.
-/

open IntermediateField in
theorem OMA.solution : type_of% @OMA.S_mo_300435.main := by
  intro n k hn hk ζ hζ a σ
  dsimp only
  intro hα
  have hroot : ∀ x : ℂ, x ^ n = 1 → ∃ j < n, x = OMA.S_mo_300435.rootAt n j := by
    intro x hx
    have : NeZero n := ⟨hn.ne'⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hx
      exact zero_ne_one hx
    have hu : Units.mk0 x hx0 ∈ rootsOfUnity n ℂ := by
      rw [_root_.mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0,
        Units.val_one]
      exact hx
    obtain ⟨j, hj, he⟩ := (Complex.mem_rootsOfUnity n _).mp hu
    exact ⟨j, hj, he.symm⟩
  have hconj : ∀ x : ℂ, x ^ n = 1 → starRingEnd ℂ x = x ^ (n - 1) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hx
      exact zero_ne_one hx
    have h1 : x * starRingEnd ℂ x = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hx hn.ne']
      norm_num
    have h2 : x * x ^ (n - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
      exact hx
    exact mul_left_cancel₀ hx0 (h1.trans h2.symm)
  have hsc : ∀ x : ℂ, x ^ n = 1 → ∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * (x ^ (n - 1)) ^ i =
      starRingEnd ℂ (∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * x ^ i) := by
    intro x hx
    rw [← hconj x hx, map_sum]
    simp only [map_mul, map_pow, map_ratCast]
  have hcoe : ∀ y : ℚ⟮ζ⟯, ((∑ i ∈ Finset.Icc 1 k, (a i : ℚ⟮ζ⟯) * y ^ i : ℚ⟮ζ⟯) : ℂ) =
      ∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * (y : ℂ) ^ i := by
    intro y
    simp only [AddSubmonoidClass.coe_finsetSum, IntermediateField.coe_mul,
      IntermediateField.coe_pow, SubfieldClass.coe_ratCast]
  have hσ : ∀ y : ℚ⟮ζ⟯, σ (∑ i ∈ Finset.Icc 1 k, (a i : ℚ⟮ζ⟯) * y ^ i) =
      ∑ i ∈ Finset.Icc 1 k, (a i : ℚ⟮ζ⟯) * σ y ^ i := by
    intro y
    simp only [map_sum, map_mul, map_pow, map_ratCast]
  have hg : ((OMA.S_mo_300435.generator ζ : ℚ⟮ζ⟯) : ℂ) = ζ := rfl
  have hgn : OMA.S_mo_300435.generator ζ ^ n = 1 :=
    Subtype.ext (by rw [IntermediateField.coe_pow, hg, hζ, IntermediateField.coe_one])
  have hc : ((σ (OMA.S_mo_300435.generator ζ) : ℚ⟮ζ⟯) : ℂ) ^ n = 1 := by
    rw [← IntermediateField.coe_pow, ← map_pow, hgn, map_one, IntermediateField.coe_one]
  have hcos : ∀ (x : ℂ) (j : ℕ), x = OMA.S_mo_300435.rootAt n j →
      (∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * x ^ i).re = OMA.S_mo_300435.cosineSum n k j a := by
    intro x j hx
    rw [hx]
    unfold OMA.S_mo_300435.rootAt OMA.S_mo_300435.cosineSum
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e : (i : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) / (n : ℂ))) =
        ((2 * Real.pi * (j : ℝ) * i / n : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [← Complex.exp_nat_mul, e, ← Complex.ofReal_ratCast, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  rw [hcoe, hg] at hα
  have hreal : starRingEnd ℂ (∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * ζ ^ i) =
      ∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * ζ ^ i := Complex.conj_eq_iff_im.mpr hα
  have hβα : (∑ i ∈ Finset.Icc 1 k,
      (a i : ℚ⟮ζ⟯) * (OMA.S_mo_300435.generator ζ ^ (n - 1)) ^ i) =
      ∑ i ∈ Finset.Icc 1 k, (a i : ℚ⟮ζ⟯) * OMA.S_mo_300435.generator ζ ^ i := by
    apply Subtype.ext
    rw [hcoe, hcoe, IntermediateField.coe_pow, hg, hsc ζ hζ, hreal]
  have h1 : ((σ (∑ i ∈ Finset.Icc 1 k,
      (a i : ℚ⟮ζ⟯) * (OMA.S_mo_300435.generator ζ ^ (n - 1)) ^ i) : ℚ⟮ζ⟯) : ℂ) =
      starRingEnd ℂ (∑ i ∈ Finset.Icc 1 k,
        (a i : ℂ) * ((σ (OMA.S_mo_300435.generator ζ) : ℚ⟮ζ⟯) : ℂ) ^ i) := by
    rw [hσ, map_pow, hcoe, IntermediateField.coe_pow, hsc _ hc]
  have h2 : ((σ (∑ i ∈ Finset.Icc 1 k,
      (a i : ℚ⟮ζ⟯) * OMA.S_mo_300435.generator ζ ^ i) : ℚ⟮ζ⟯) : ℂ) =
      ∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * ((σ (OMA.S_mo_300435.generator ζ) : ℚ⟮ζ⟯) : ℂ) ^ i := by
    rw [hσ, hcoe]
  rw [hβα] at h1
  have hT := h1.symm.trans h2
  obtain ⟨j, hj, hzj⟩ := hroot ζ hζ
  obtain ⟨j', hj', hcj⟩ := hroot _ hc
  refine ⟨?_, j, hj, j', hj', hzj, hcj, ?_, ?_⟩
  · rw [h2]
    exact Complex.conj_eq_iff_im.mp hT
  · rw [hcoe, hg]
    exact hcos ζ j hzj
  · rw [h2]
    exact hcos _ j' hcj
