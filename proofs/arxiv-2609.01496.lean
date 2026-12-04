import OMAStatements.S_arxiv_2609_01496
import Mathlib

/-!
Each `label i + sector (i - 1) + sector i` is even. Summing over the cycle, the two sector sums
are equal (reindexing by the rotation), so the sum of the labels is an even number minus twice
the sector sum.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_01496.main := by
  rintro k n _ labels ⟨sectors, h⟩
  have h0 : ∀ i, ∃ c, (labels i).val + (sectors ((finRotate n).symm i)).val
      + (sectors i).val = c + c := by
    intro i
    obtain ⟨_, _, he⟩ := h i
    exact he
  choose g hg using h0
  have h1 : ∑ i, ((labels i).val + (sectors ((finRotate n).symm i)).val + (sectors i).val)
      = ∑ i, g i + ∑ i, g i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hg i
  have h2 : ∑ i, (sectors ((finRotate n).symm i)).val = ∑ i, (sectors i).val :=
    Equiv.sum_comp (finRotate n).symm (fun i => (sectors i).val)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h2] at h1
  show ∃ r, ∑ i, (labels i).val = r + r
  exact ⟨∑ i, g i - ∑ i, (sectors i).val, by omega⟩
