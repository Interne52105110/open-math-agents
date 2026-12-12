import OMAStatements.S_mo_316034
import Mathlib

/-!
The Gram matrix factors through three coordinates and has determinant
zero. Expand along the first row and use the vanishing diagonal.
The final product is the negative of that determinant in square roots.
-/

open OMA.S_mo_316034 in
theorem OMA.solution : type_of% @OMA.S_mo_316034.main := by
  have gram (u v w z : Fin 3 → ℝ) (hu : isLightlike u) (hv : isLightlike v)
      (hw : isLightlike w) (hz : isLightlike z) :
      (lorentz u v * lorentz w z + lorentz u z * lorentz v w -
        lorentz u w * lorentz v z)^2 =
        4 * lorentz u v * lorentz w z * lorentz u z * lorentz v w := by
    have expand (a b c d e f : ℝ)
        (h : Matrix.det !![0,a,b,c; a,0,d,e; b,d,0,f; c,e,f,0] = 0) :
        (a*f+c*d-b*e)^2 = 4*a*f*c*d := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four] at h
      simp only [Matrix.det_fin_three] at h
      change (-1)^0 * 0 * (0*0*0 - 0*f*f - d*d*0 + d*f*e + e*d*f - e*0*e) +
          (-1)^1 * a * (a*0*0 - a*f*f - d*b*0 + d*f*c + e*b*f - e*0*c) +
          (-1)^2 * b * (a*d*0 - a*f*e - 0*b*0 + 0*f*c + e*b*e - e*d*c) +
          (-1)^3 * c * (a*d*f - a*0*e - 0*b*f + 0*0*c + d*b*e - d*d*c) = 0 at h
      linear_combination h
    let A : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of ![u,v,w,z]
    let B : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i j =>
      if i = 0 then A j i else -A j i
    have det : (A * B).det = 0 := by
      by_contra hn
      have hr := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
      rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))] at hr
      norm_num at hr
    have entry (i j) : (A * B) i j = lorentz (A i) (A j) := by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, B, lorentz, sub_eq_add_neg]
      ring
    have sym (x y : Fin 3 → ℝ) : lorentz x y = lorentz y x := by unfold lorentz; ring
    apply expand
    convert det using 2
    ext i j
    rw [entry]
    unfold isLightlike at hu hv hw hz
    fin_cases i <;> fin_cases j
    · exact hu.symm
    · rfl
    · rfl
    · rfl
    · exact sym u v
    · exact hv.symm
    · rfl
    · rfl
    · exact sym u w
    · exact sym v w
    · exact hw.symm
    · rfl
    · exact sym u z
    · exact sym v z
    · exact sym w z
    · exact hz.symm
  refine ⟨?_, gram, ?_⟩
  · intro u v w z a b c d ha hb hc hd
    have scale (x y : Fin 3 → ℝ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
        lambdaLen (r • x) (s • y) = Real.sqrt r * Real.sqrt s * lambdaLen x y := by
      have e : lorentz (r • x) (s • y) = r*s*lorentz x y := by
        simp only [lorentz, Pi.smul_apply, smul_eq_mul]
        ring
      rw [lambdaLen, e, Real.sqrt_mul (mul_nonneg hr.le hs.le), Real.sqrt_mul hr.le, lambdaLen]
    unfold crossRatio
    rw [scale _ _ _ _ ha hb, scale _ _ _ _ hc hd, scale _ _ _ _ ha hd, scale _ _ _ _ hb hc]
    let k := Real.sqrt a * Real.sqrt b * Real.sqrt c * Real.sqrt d
    have hk : k ≠ 0 := by unfold k; positivity
    convert mul_div_mul_left (lambdaLen u v * lambdaLen w z) (lambdaLen u z * lambdaLen v w) hk using 2 <;>
      unfold k <;> ring
  · intro u v w z hu hv hw hz h₁ h₂ h₃ h₄ h₅ h₆
    have h := gram u v w z hu hv hw hz
    rw [← Real.sq_sqrt h₁, ← Real.sq_sqrt h₂, ← Real.sq_sqrt h₃,
      ← Real.sq_sqrt h₄, ← Real.sq_sqrt h₅, ← Real.sq_sqrt h₆] at h
    unfold lambdaLen
    linear_combination -h
