import OMAStatements.S_mo_154975
import Mathlib

/-!
Represent a quaternion by the complex matrix with first row (a+bi,c+di).
Its determinant is the squared norm. Unitarity makes the adjugate equal
to the conjugate transpose, so the first row determines the inverse map.
-/

open OMA.S_mo_154975 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_154975.main := by
  let M (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
    !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
  have detM (q : Quaternion ℝ) : (M q).det = (q.normSq : ℂ) := by
    apply Complex.ext <;> simp [M, det_fin_two, Quaternion.normSq_def', pow_two] <;> ring
  have adj (q : Quaternion ℝ) : (M q)ᴴ = adjugate (M q) := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [M, adjugate_fin_two]
  let F (q : UnitQuaternions) : SU2 := by
    have h : q.val.normSq = 1 := q.property
    have d : (M q.val).det = 1 := by rw [detM, h, Complex.ofReal_one]
    refine ⟨⟨M q.val, d⟩, ?_⟩
    change (M q.val)ᴴ * M q.val = 1
    rw [adj, adjugate_mul, d, one_smul]
  let Q (A : SU2) : Quaternion ℝ :=
    ⟨(A.val.val 0 0).re, (A.val.val 0 0).im, (A.val.val 0 1).re, (A.val.val 0 1).im⟩
  have recover (A : SU2) : M (Q A) = A.val.val := by
    let B := A.val.val
    have h : Bᴴ * B = 1 := A.property
    have d : B.det = 1 := A.val.property
    have e : Bᴴ = adjugate B := by
      calc
        Bᴴ = Bᴴ * (B * adjugate B) := by rw [mul_adjugate, d, one_smul, Matrix.mul_one]
        _ = adjugate B := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
    have a := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) e
    have b := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 1 0) e
    simp [adjugate_fin_two] at a b
    change M (Q A) = B
    ext i j : 2
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact (show M (Q A) 1 0 = -(starRingEnd ℂ) (B 0 1) from
        Complex.ext rfl (neg_neg _).symm).trans (by rw [b, neg_neg]; rfl)
    · exact a
  have unit (A : SU2) : (Q A).normSq = 1 := by
    apply Complex.ofReal_injective
    rw [← detM, recover, A.val.property, Complex.ofReal_one]
  refine ⟨{ toFun := F
            invFun := fun A => ⟨Q A, unit A⟩
            left_inv := fun _ => rfl
            right_inv := fun A => Subtype.ext (Subtype.ext (recover A))
            map_mul' := ?_ }⟩
  intro p q
  apply Subtype.ext
  apply Subtype.ext
  change M (p.val * q.val) = M p.val * M q.val
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
