import OMAStatements.S_mo_382757
import Mathlib

/-!
Identify the coefficient using the characteristic polynomial of the negative
matrix. Compute the real trace in a tower basis. Factor the inverse polarization
as a Gram matrix to express positivity as a sum over columns.
-/

open OMA.S_mo_382757 Matrix in
open scoped ComplexOrder MatrixOrder ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_382757.main := by
  classical
  intro g hg P Q hp hq hpq
  have : Nonempty (Fin g) := ⟨⟨0,hg⟩⟩
  have ph := hp.1
  have qh : Qᴴ = Q := by
    have e := congrArg Matrix.conjTranspose hq
    rw [conjTranspose_mul, ph, conjTranspose_one] at e
    rw [← one_mul Qᴴ, ← hq, Matrix.mul_assoc, e, mul_one]
  have qa (A : Matrix (Fin g) (Fin g) ℂ) : Q * (P * A) = A := by
    rw [← Matrix.mul_assoc, hq, one_mul]
  have pa (A : Matrix (Fin g) (Fin g) ℂ) : P * (Q * A) = A := by
    rw [← Matrix.mul_assoc, hpq, one_mul]
  have anti (A B : Matrix (Fin g) (Fin g) ℂ) :
      rosati P Q (rosati P Q A) = A ∧ rosati P Q (A * B) = rosati P Q B * rosati P Q A := by
    simp only [rosati, conjTranspose_mul, ph, qh, conjTranspose_conjTranspose,
      Matrix.mul_assoc, qa, pa, hq, mul_one, and_self]
  have sym (A : Matrix (Fin g) (Fin g) ℂ) :
      IsRosatiSymmetric P Q A ↔ (P * A)ᴴ = P * A := by
    unfold IsRosatiSymmetric rosati
    rw [conjTranspose_mul, ph, Matrix.mul_assoc]
    constructor
    · intro h
      simpa only [pa] using congrArg (P * ·) h
    · intro h
      rw [h, qa]
  have tr (A : Matrix (Fin g) (Fin g) ℂ) : intersectionForm A = A.trace := by
    have e : intersectionPoly A = (-A).charpoly := by
      unfold intersectionPoly Matrix.charpoly
      congr 1
      ext i j
      rw [charmatrix_apply]
      by_cases h : i = j <;> simp [h]
    have t := Matrix.trace_eq_neg_charpoly_coeff (-A)
    rw [trace_neg, Fintype.card_fin, neg_inj] at t
    rw [intersectionForm, e, t]
  have realTr (A : Matrix (Fin g) (Fin g) ℂ) (ha : IsRosatiSymmetric P Q A) :
      A.trace.im = 0 := by
    have h : star A.trace = A.trace := by
      rw [← trace_conjTranspose]
      calc
        _ = (Q * Aᴴ * P).trace := by rw [trace_mul_cycle, hpq, one_mul]
        _ = _ := congrArg Matrix.trace ha
    have e := congrArg Complex.im h
    simp at e
    linarith
  refine ⟨anti, ?_, sym, ?_, tr, ?_, ?_, ?_, ?_⟩
  · intro A u v
    have form (x y : Fin g → ℂ) :
        hermitianForm P x y = star y ⬝ᵥ (P *ᵥ x) := by
      simp [hermitianForm, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    rw [form, form, star_mulVec, dotProduct_mulVec, dotProduct_mulVec,
      vecMul_vecMul, dotProduct_mulVec, vecMul_vecMul]
    simp only [rosati, conjTranspose_mul, ph, qh, conjTranspose_conjTranspose,
      Matrix.mul_assoc, hq, mul_one]
  · intro H hh
    rw [sym, pa]
    exact ⟨hh, rfl⟩
  · intro m
    simp [tr, trace_smul]
  · intro A b M hb
    let f := Matrix.mulVecLin A
    have tm : LinearMap.toMatrix b b (f.restrictScalars ℝ) = M.map (Int.cast : ℤ → ℝ) := by
      ext i j
      rw [LinearMap.toMatrix_apply, LinearMap.restrictScalars_apply]
      change b.repr (A.mulVec (b j)) i = (M i j : ℝ)
      rw [hb]
      have cast (n : ℤ) (x : Fin g → ℂ) : (n : ℂ) • x = (n : ℝ) • x := by
        funext l
        simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_intCast, smul_eq_mul]
      simp_rw [cast]
      simp [Finsupp.single_apply]
    have ht : (M.trace : ℝ) = 2 * A.trace.re := by
      let d := Complex.basisOneI.smulTower (Pi.basisFun ℂ (Fin g))
      have e := LinearMap.trace_eq_matrix_trace ℝ b (f.restrictScalars ℝ)
      rw [tm, LinearMap.trace_eq_matrix_trace ℝ d] at e
      calc
        (M.trace : ℝ) = (M.map (Int.cast : ℤ → ℝ)).trace := by simp [trace]
        _ = _ := by
          rw [← e]
          simp [trace, d, Fintype.sum_prod_type, Fin.sum_univ_two, LinearMap.toMatrix_apply,
            Module.Basis.smulTower_apply, Module.Basis.smulTower_repr, f,
            Complex.coe_basisOneI_repr, two_mul]
    refine ⟨ht, fun h => ?_⟩
    rw [tr]
    refine ⟨realTr A h, ?_⟩
    apply Complex.ext <;> simp [realTr A h, ht]
  · intro A ha
    have hs : IsRosatiSymmetric P Q (rosati P Q A * A) := by
      unfold IsRosatiSymmetric
      rw [(anti _ _).2, (anti A A).1]
    rw [tr]
    refine ⟨hs, realTr _ hs, ?_⟩
    have pd : P.PosDef := by
      apply PosDef.of_dotProduct_mulVec_pos ph
      intro v hv
      apply RCLike.pos_iff.mpr
      refine ⟨?_, Matrix.IsHermitian.im_star_dotProduct_mulVec_self ph v⟩
      change 0 < (star v ⬝ᵥ (P *ᵥ v)).re
      simpa [hermitianForm, dotProduct, mulVec, Finset.mul_sum, mul_assoc] using hp.2 v hv
    have qpos : Q.PosSemidef := by
      have h := pd.posSemidef.conjTranspose_mul_mul_same Q
      rwa [qh, hq, one_mul] at h
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp qpos.nonneg
    rw [star_eq_conjTranspose] at hB
    let D := A * Bᴴ
    have hd : D ≠ 0 := by
      intro h
      apply ha
      calc
        A = D * B * P := by
          rw [show D = A * Bᴴ from rfl, Matrix.mul_assoc A, ← hB, Matrix.mul_assoc, hq, mul_one]
        _ = 0 := by rw [h, zero_mul, zero_mul]
    have e : (rosati P Q A * A).trace = (Dᴴ * P * D).trace := by
      unfold D rosati
      rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc _ A Bᴴ,
        trace_mul_comm _ Bᴴ, hB]
      simp only [Matrix.mul_assoc]
    rw [e, trace, Complex.re_sum]
    have coeff (i : Fin g) : (Dᴴ * P * D).diag i =
        hermitianForm P (fun j => D j i) (fun j => D j i) := by
      rw [Matrix.mul_assoc]
      simp [hermitianForm, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    simp_rw [coeff]
    apply Finset.sum_pos'
    · intro i _
      by_cases h : (fun j => D j i) = 0
      · rw [h]
        simp [hermitianForm]
      · exact (hp.2 _ h).le
    · have h : ∃ i, (fun j => D j i) ≠ 0 := by
        by_contra! h
        exact hd (Matrix.ext fun i j => congrFun (h j) i)
      obtain ⟨i,hi⟩ := h
      exact ⟨i, Finset.mem_univ _, hp.2 _ hi⟩
  · intro K _ _ b x A S T h e
    rw [tr, e, trace_mul_cycle, h, one_mul, Algebra.trace_eq_matrix_trace b]
    simp [trace]
