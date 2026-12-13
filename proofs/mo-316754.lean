import OMAStatements.S_mo_316754
import Mathlib

/-!
Complete the orthonormal pair by its cross product. The determinant condition
forces the last row to have dot product one with this unit vector, hence to
equal it. Both maps are polynomial in the coordinates.
-/

open Matrix OMA.S_mo_316754 in
theorem OMA.solution : type_of% @OMA.S_mo_316754.main := by
  let S := specialOrthogonalGroup (Fin 3) ℝ
  have rows (A : ↥S) (i j : Fin 3) :
      A.val i ⬝ᵥ A.val j = if i = j then 1 else 0 := by
    have h := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp (mem_specialOrthogonalGroup_iff.mp A.property).1
    rw [← Matrix.one_apply, ← h]
    rfl
  let g : ↥S → POC := fun A => ⟨(A.val 0, A.val 1),
    by simpa using rows A 0 0, by simpa using rows A 1 1, by simpa using rows A 0 1⟩
  have unitCross (p : POC) :
      (p.val.1 ⨯₃ p.val.2) ⬝ᵥ (p.val.1 ⨯₃ p.val.2) = 1 := by
    rw [cross_dot_cross, p.property.1, p.property.2.1, p.property.2.2]
    ring
  let f : POC → ↥S := fun p => ⟨Matrix.of ![p.val.1, p.val.2, p.val.1 ⨯₃ p.val.2], by
    let x := p.val.1
    let y := p.val.2
    apply mem_specialOrthogonalGroup_iff.mpr
    constructor
    · apply (mem_orthogonalGroup_iff (Fin 3) ℝ).mpr
      ext i j
      rw [Matrix.one_apply]
      fin_cases i <;> fin_cases j
      · rw [if_pos (by decide)]
        exact p.property.1
      · rw [if_neg (by decide)]
        exact p.property.2.2
      · rw [if_neg (by decide)]
        exact dot_self_cross x y
      · rw [if_neg (by decide)]
        exact (dotProduct_comm y x).trans p.property.2.2
      · rw [if_pos (by decide)]
        exact p.property.2.1
      · rw [if_neg (by decide)]
        exact dot_cross_self x y
      · rw [if_neg (by decide)]
        exact (dotProduct_comm (x ⨯₃ y) x).trans (dot_self_cross x y)
      · rw [if_neg (by decide)]
        exact (dotProduct_comm (x ⨯₃ y) y).trans (dot_cross_self x y)
      · rw [if_pos (by decide)]
        exact unitCross p
    · exact (triple_product_eq_det x y (x ⨯₃ y)).symm.trans
        ((triple_product_permutation (x ⨯₃ y) x y).symm.trans (unitCross p))⟩
  refine ⟨{ toFun := f, invFun := g, left_inv := fun _ => rfl, right_inv := ?_,
            continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · intro A
    have eq : Matrix.of ![A.val 0, A.val 1, A.val 2] = A.val := by
      ext i j
      fin_cases i <;> rfl
    have hd : A.val 2 ⬝ᵥ (A.val 0 ⨯₃ A.val 1) = 1 := by
      rw [triple_product_permutation, triple_product_eq_det]
      exact (congrArg Matrix.det eq).trans (mem_specialOrthogonalGroup_iff.mp A.property).2
    have hu : (A.val 0 ⨯₃ A.val 1) ⬝ᵥ (A.val 0 ⨯₃ A.val 1) = 1 := unitCross (g A)
    have he : A.val 0 ⨯₃ A.val 1 = A.val 2 := by
      apply sub_eq_zero.mp
      apply dotProduct_self_eq_zero.mp
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hu, hd,
        dotProduct_comm _ (A.val 2), hd, rows]
      norm_num
    apply Subtype.ext
    change Matrix.of ![A.val 0, A.val 1, A.val 0 ⨯₃ A.val 1] = A.val
    rw [he, eq]
  · apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [cross_apply] <;> fun_prop
  · apply Continuous.subtype_mk
    exact Continuous.prodMk (continuous_pi fun j => continuous_subtype_val.matrix_elem 0 j)
      (continuous_pi fun j => continuous_subtype_val.matrix_elem 1 j)
