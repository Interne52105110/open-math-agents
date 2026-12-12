import OMAStatements.S_mo_280568
import Mathlib

/-!
Right multiplication preserves row congruence. Apply this to a product and to multiplication by the inverse.
-/

theorem OMA.solution : type_of% @OMA.S_mo_280568.main := by
  intro R _ I n
  let M := Matrix (Fin (n+1)) (Fin (n+1)) R
  let P (A B : M) := ∀ j, A (Fin.last n) j - B (Fin.last n) j ∈ I
  have mul (A B : M) (h : P A 1) : P (A * B) B := by
    intro j
    change ((A * B) - B) (Fin.last n) j ∈ I
    rw [show A * B - B = (A - 1) * B by rw [sub_mul, one_mul], Matrix.mul_apply]
    exact I.sum_mem fun k _ => I.mul_mem_right _ (h k)
  refine ⟨{ carrier := {A | P A.val 1}
            one_mem' := fun j => by simp
            mul_mem' := ?_
            inv_mem' := ?_ }, fun _ => Iff.rfl⟩
  · intro A B hA hB j
    have h := I.add_mem (mul A.val B.val hA j) (hB j)
    rw [sub_add_sub_cancel] at h
    exact h
  · intro A hA j
    have h := mul A.val (A⁻¹).val hA j
    rw [show A.val * (A⁻¹).val = (1 : M) from A.val_inv] at h
    exact (I.neg_mem_iff.mp (by rw [neg_sub]; exact h))
