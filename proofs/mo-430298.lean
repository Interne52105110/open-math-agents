import OMAStatements.S_mo_430298
import Mathlib

/-!
The equivalence swaps the order of the indices: a matrix of matrix affine maps with values in the
scalars is the same as a matrix affine map with matrix values. Continuity at level one and the
affinity condition are both checked entrywise. The compactness hypothesis is not needed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430298.main := by
  intro V _ _ _ K hK r _
  refine ⟨{ toFun := fun F => ⟨fun n x i j a b => (F a b).val n x i j, ?_, ?_⟩,
            invFun := fun G a b => ⟨fun n x i j => G.val n x i j a b, ?_, ?_⟩,
            left_inv := ?_, right_inv := ?_ }, ?_⟩
  · exact continuous_matrix fun i j => continuous_matrix fun a b =>
      ((F a b).property.1.matrix_elem i j)
  · intro k m n a' ha x
    funext s t a b
    show (F a b).val m ⟨_, _⟩ s t = _
    rw [(F a b).property.2 k m n a' ha x]
    simp only [OMA.S_mo_430298.BlockCombine, Matrix.sum_apply]
    rfl
  · exact continuous_matrix fun i j => (G.property.1.matrix_elem i j).matrix_elem a b
  · intro k m n a' ha x
    funext s t
    show G.val m ⟨_, _⟩ s t a b = _
    rw [G.property.2 k m n a' ha x]
    simp only [OMA.S_mo_430298.BlockCombine, Matrix.sum_apply, Matrix.smul_apply]
  · intro F
    funext a b
    exact Subtype.ext rfl
  · intro G
    exact Subtype.ext rfl
  · exact fun _ _ _ _ _ _ _ => rfl
