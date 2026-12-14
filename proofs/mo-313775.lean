import OMAStatements.S_mo_313775
import Mathlib

/-!
The point with first coordinate the square root of two contributes that coordinate to the torsion field. Squaring all first coordinates yields only zero and two, leaving the Weber field inside the Gaussian rationals.
-/

open OMA.S_mo_313775 WeierstrassCurve in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313775.main) := by
  classical
  intro he
  have neg (x y : ℂ) : EC.negY x y = -y := by
    simp [Affine.negY, EC, E, WeierstrassCurve.baseChange]
  have eq (x y : ℂ) : EC.Equation x y ↔ y ^ 2 = x ^ 3 + -2 * x := by
    simp [Affine.equation_iff, EC, E, WeierstrassCurve.baseChange]
  have small : weberField ≤ K := by
    apply sup_le le_rfl
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨x, y, ⟨h, ht⟩, rfl⟩
    rw [two_smul, ← neg_eq_iff_add_eq_zero, Affine.Point.neg_some,
      Affine.Point.some.injEq] at ht
    have hy := ht.2
    rw [neg] at hy
    have hz := neg_eq_self.mp hy
    have hc := (eq x y).mp ((EC.nonsingular_iff x y).mp h).1
    rw [hz] at hc
    have hprod : x * (x ^ 2 - 2) = 0 := by linear_combination -hc
    rcases mul_eq_zero.mp hprod with hx | hx
    · rw [hx, zero_pow (by decide : 2 ≠ 0)]
      exact K.zero_mem
    · rw [sub_eq_zero.mp hx]
      rw [show (2 : ℂ) = 1 + 1 by norm_num]
      exact K.add_mem K.one_mem K.one_mem
  let a : ℂ := (Real.sqrt 2 : ℝ)
  have ha : a ^ 2 = 2 := by
    unfold a
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have ht : affineTwoTorsion a 0 := by
    have h : EC.Nonsingular a 0 := by
      rw [Affine.nonsingular_iff, eq]
      constructor
      · linear_combination -a * ha
      · left
        norm_num [EC, E, WeierstrassCurve.baseChange, ha]
    refine ⟨h, ?_⟩
    rw [two_smul, ← neg_eq_iff_add_eq_zero, Affine.Point.neg_some,
      Affine.Point.some.injEq, neg, neg_zero]
    exact ⟨rfl, rfl⟩
  have hm : a ∈ torsionField :=
    (show IntermediateField.adjoin ℚ
      {z | ∃ x y : ℂ, affineTwoTorsion x y ∧ (z = x ∨ z = y)} ≤ torsionField from le_sup_right)
      (IntermediateField.subset_adjoin _ _ ⟨a, 0, ht, Or.inl rfl⟩)
  rw [he] at hm
  have rat (x : ℂ) (hx : x ∈ K) : ∃ r s : ℚ, x.re = r ∧ x.im = s := by
    unfold K at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain rfl : z = Complex.I := hz
      exact ⟨0, 1, by simp⟩
    | algebraMap q => exact ⟨q, 0, by simp⟩
    | add x y _ _ ih jh =>
      obtain ⟨r, s, hr, hs⟩ := ih
      obtain ⟨t, u, ht, hu⟩ := jh
      exact ⟨r + t, s + u, by simp [hr, hs, ht, hu]⟩
    | inv x _ ih =>
      obtain ⟨r, s, hr, hs⟩ := ih
      exact ⟨r / (r * r + s * s), -s / (r * r + s * s),
        by simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hr, hs]⟩
    | mul x y _ _ ih jh =>
      obtain ⟨r, s, hr, hs⟩ := ih
      obtain ⟨t, u, ht, hu⟩ := jh
      exact ⟨r * t - s * u, r * u + s * t, by simp [hr, hs, ht, hu]⟩
  obtain ⟨r, _, hr, _⟩ := rat a (small hm)
  exact irrational_sqrt_two ⟨r, hr.symm⟩
