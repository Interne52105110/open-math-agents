import OMAStatements.S_mo_296890
import Mathlib

/-!
Expand the first row for the square identity. The transformed Pfaffian
is alternating in the columns, so its value on the standard basis suffices.
The Chern inequality follows by summing squared differences.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_296890.main := by
  intro F _ _ _
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro A h pf
    have sk (i j : Fin 4) : A j i = -A i j := congrFun (congrFun h i) j
    have d (i : Fin 4) : A i i = 0 := by linarith [sk i i]
    constructor
    · rw [det_succ_row_zero]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_three, submatrix_apply]
      change (-1 : F) ^ 0 * A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) + ((-1 : F) ^ 1 * A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) + ((-1 : F) ^ 2 * A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) + ((-1 : F) ^ 3 * A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) + (0)))) = (pf A)^2
      dsimp [pf]
      rw [d 0, d 1, d 2, d 3, sk 0 1, sk 0 2, sk 0 3, sk 1 2, sk 1 3, sk 2 3]
      ring
    intro Q
    let B (x y : Fin 4 → F) := x ⬝ᵥ (A *ᵥ y)
    have neg (x y) : B x y = -B y x := by
      unfold B
      rw [dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct,
        dotProduct_comm]
    have diag (x) : B x x = 0 := by linarith [neg x x]
    let dec4 : DecidableEq (Fin 4) := inferInstance
    let L : (Fin 4 → F) [⋀^Fin 4]→ₗ[F] F :=
      { toFun := fun v => B (v 0) (v 1) * B (v 2) (v 3) -
          B (v 0) (v 2) * B (v 1) (v 3) + B (v 0) (v 3) * B (v 1) (v 2)
        map_update_add' := by
          intro dec v i x y
          cases Subsingleton.elim dec4 dec
          fin_cases i <;> simp [Function.update, B, mulVec_add, add_dotProduct, dotProduct_add] <;> ring
        map_update_smul' := by
          intro dec v i c x
          cases Subsingleton.elim dec4 dec
          fin_cases i <;> simp [Function.update, B, mulVec_smul, smul_dotProduct, dotProduct_smul] <;> ring
        map_eq_zero_of_eq' := by
          intro v i j he hn
          fin_cases i <;> fin_cases j <;> simp at hn he <;> rw [he] <;>
            simp only [diag, zero_mul, mul_zero] <;>
            grind [neg] }
    have evalL (M : Matrix (Fin 4) (Fin 4) F) : L Mᵀ = pf (Mᵀ * A * M) := by
      rw [Matrix.mul_assoc]
      rfl
    have base : L (Pi.basisFun F (Fin 4)) = pf A := by
      have e : ⇑(Pi.basisFun F (Fin 4)) = (1 : Matrix (Fin 4) (Fin 4) F)ᵀ := by
        ext i j
        simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
      rw [e, evalL, transpose_one, one_mul, mul_one]
    rw [← evalL]
    calc
      _ = (L (Pi.basisFun F (Fin 4)) • (Pi.basisFun F (Fin 4)).det) Qᵀ :=
        congrArg (fun f : (Fin 4 → F) [⋀^Fin 4]→ₗ[F] F => f Qᵀ)
          (L.eq_smul_basis_det (Pi.basisFun F (Fin 4)))
      _ = _ := by
        rw [base]
        change pf A * (Pi.basisFun F (Fin 4)).det Qᵀ = _
        rw [Pi.basisFun_det, mul_comm]
        exact congrArg (· * pf A) (det_transpose Q)
  · intro a b r s ha hb R S g
    have e : g = a + b - 2*r + s^2/6 := by dsimp [g, R, S]; ring
    refine ⟨e, ?_⟩
    rw [e]
    rintro rfl
    have hs := sq_nonneg s
    refine ⟨by linarith, ⟨fun h => ?_, ?_⟩, abs_le.mpr ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩
    · exact ⟨by linarith, by linarith, sq_eq_zero_iff.mp (by linarith)⟩
    · rintro ⟨rfl,rfl,rfl⟩
      norm_num
    · intro h
      rcases le_total b a with h'|h'
      · rw [abs_of_nonneg (sub_nonneg.mpr h')] at h
        exact ⟨sq_eq_zero_iff.mp (by linarith), Or.inr (by linarith)⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr h')] at h
        exact ⟨sq_eq_zero_iff.mp (by linarith), Or.inl (by linarith)⟩
    · rintro ⟨rfl, h|h⟩
      · rw [h, zero_sub, abs_neg, abs_of_nonneg hb]
        ring
      · rw [h, sub_zero, abs_of_nonneg ha]
        ring
  · exact ⟨0,0,3,6,le_rfl,le_rfl,by norm_num,by norm_num,by norm_num⟩
  · intro c hc
    exact ⟨c,2,1,0,hc.le,by norm_num,by norm_num,by ring⟩
  · intro n k a b
    have e : 2 * (((n : F) - 1) * a ^ 2 - 2 * (n : F) * b) =
        ∑ i, ∑ j, (k i - k j)^2 := by
      dsimp [a,b]
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul]
      ring
    have nn (i : Fin n) := Finset.sum_nonneg (s := Finset.univ)
      (fun j _ => sq_nonneg (k i - k j))
    have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nn i)
    refine ⟨e, by linarith, ⟨fun he i j => ?_, fun he => ?_⟩⟩
    · have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp
        (show ∑ i, ∑ j, (k i - k j)^2 = 0 by linarith) i (Finset.mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (k i - k j))).mp z j
          (Finset.mem_univ _)))
    · have z : ∑ i, ∑ j, (k i - k j)^2 = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [he i j]
      linarith
  · intros
    ring
  · exact ⟨4,2,2,by norm_num,by norm_num⟩
