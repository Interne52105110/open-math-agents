import OMAStatements.S_mo_273643
import Mathlib

/-!
Take the columns that are zero on every chosen row. Every other column carries a one in some
chosen row, so it lies in the union over the chosen rows of their sets of ones, whose size is
at most rows.card * d. Hence at least N - rows.card * d columns remain.
-/

theorem OMA.solution : type_of% @OMA.S_mo_273643.main := by
  intro M N d A hA rows
  classical
  refine ⟨Finset.univ.filter (fun j => ∀ i ∈ rows, A i j = false), ?_, ?_⟩
  · have hB : (rows.biUnion (fun i => Finset.univ.filter (fun j => A i j = true))).card
        ≤ rows.card * d := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ i ∈ rows, (Finset.univ.filter (fun j => A i j = true)).card
          ≤ ∑ _i ∈ rows, d := Finset.sum_le_sum (fun i _ => hA i)
        _ = rows.card * d := by rw [Finset.sum_const, smul_eq_mul]
    have hU : (Finset.univ : Finset (Fin N)) ⊆
        rows.biUnion (fun i => Finset.univ.filter (fun j => A i j = true)) ∪
          Finset.univ.filter (fun j => ∀ i ∈ rows, A i j = false) := by
      intro j _
      by_cases hj : j ∈ rows.biUnion (fun i => Finset.univ.filter (fun j => A i j = true))
      · exact Finset.mem_union_left _ hj
      · apply Finset.mem_union_right
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => ?_⟩
        by_contra hc
        apply hj
        rw [Finset.mem_biUnion]
        exact ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hc⟩⟩
    have h1 := (Finset.card_le_card hU).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  · intro i hi j hj
    exact (Finset.mem_filter.1 hj).2 i hi
