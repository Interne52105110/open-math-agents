import OMAStatements.S_mo_429643
import Mathlib

/-!
Use the product formula entrywise. In the first superdiagonal only two
terms survive. The inverse entries follow by induction on the column.
-/

open OMA.S_mo_429643 in
theorem OMA.solution : type_of% @OMA.S_mo_429643.main := by
  intro F _ n
  have one : superdiagSum (1 : Matrix (Fin n) (Fin n) F) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Matrix.one_apply_ne
    simp
  have add (A B : Matrix (Fin n) (Fin n) F) (ha : IsUpperUnitriangular A)
      (hb : IsUpperUnitriangular B) :
      superdiagSum (A * B) = superdiagSum A + superdiagSum B := by
    unfold superdiagSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    let i : Fin n := ⟨k.val, by omega⟩
    let j : Fin n := ⟨k.val+1, by omega⟩
    have ne : i ≠ j := by simp [i,j]
    change (A * B) i j = A i j + B i j
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sum_eq_single_of_mem i (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩),
      hb.2, ha.2, mul_one, one_mul]
    intro l hl hli
    have hlj := (Finset.mem_erase.mp hl).1
    by_cases h : l < i
    · rw [ha.1 _ _ h, zero_mul]
    · have h' : j < l := by
        have hv : j.val = i.val + 1 := rfl
        omega
      rw [hb.1 _ _ h', mul_zero]
  refine ⟨?_, ?_, ?_, ?_, one, add, ?_⟩
  · intro A h
    rw [Matrix.det_of_isUpperTriangular (show A.IsUpperTriangular from fun i j => h.1 i j)]
    exact Finset.prod_eq_one fun i _ => h.2 i
  · exact ⟨fun _ _ h => Matrix.one_apply_ne (ne_of_gt h), Matrix.one_apply_eq⟩
  · intro A B ha hb
    have ta : A.IsUpperTriangular := fun i j => ha.1 i j
    have tb : B.IsUpperTriangular := fun i j => hb.1 i j
    refine ⟨fun _ _ h => ta.mul tb h, fun i => ?_⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      ha.2, hb.2, one_mul]
    intro j _ h
    rcases lt_or_gt_of_ne h with h | h
    · rw [ha.1 _ _ h, zero_mul]
    · rw [hb.1 _ _ h, mul_zero]
  · intro A ha
    let B := (A⁻¹).val
    have he : B * A.val = 1 := congrArg Subtype.val (inv_mul_cancel A)
    have aux (j : Fin n) : ∀ i : Fin n, j ≤ i → B i j = (1 : Matrix (Fin n) (Fin n) F) i j := by
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        intro i hij
        conv => rhs; rw [← he, Matrix.mul_apply]
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), ha.2, mul_one]
        intro k _ h
        rcases lt_or_gt_of_ne h with h | h
        · rw [ih k h i (h.le.trans hij), Matrix.one_apply_ne (ne_of_gt (h.trans_le hij)), zero_mul]
        · rw [ha.1 _ _ h, mul_zero]
    exact ⟨fun i j h => (aux j i h.le).trans (Matrix.one_apply_ne (ne_of_gt h)),
      fun i => (aux i i le_rfl).trans (Matrix.one_apply_eq _)⟩
  · intro G _ ψ h0 h
    exact ⟨by rw [one, h0], fun A B ha hb => by rw [add A B ha hb, h]⟩
