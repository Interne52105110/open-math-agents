import OMAStatements.S_mo_194567
import Mathlib

/-!
The neighbourhood of v has `degree v = 30` vertices by regularity. For w adjacent to v, the
neighbours of w inside the induced graph on N(v) are exactly the common neighbours of v and w,
of which there are 8 since v and w are adjacent.
-/

theorem OMA.solution : type_of% @OMA.S_mo_194567.main := by
  intro V _ _ G _ h v
  refine ⟨?_, fun w => ?_⟩
  · rw [SimpleGraph.card_neighborSet_eq_degree]
    exact h.regular v
  · rw [← SimpleGraph.card_neighborSet_eq_degree, ← h.of_adj v w w.2]
    exact Fintype.card_congr
      { toFun := fun u => ⟨u.1.1, (G.mem_commonNeighbors).2 ⟨u.1.2, u.2⟩⟩
        invFun := fun u => ⟨⟨u.1, ((G.mem_commonNeighbors).1 u.2).1⟩,
          ((G.mem_commonNeighbors).1 u.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
