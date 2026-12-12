import OMAStatements.S_mo_437865
import Mathlib

/-!
Sort the tuple and count the entries below the threshold. Reindex
the filtered sum by the sorting permutation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_437865.main := by
  refine ⟨fun f _ _ h => Finset.sum_Ico_eq_sub f h, ?_⟩
  intro N f β
  let σ := Tuple.sort β
  have hm : Monotone (β ∘ σ) := Tuple.monotone_sort β
  refine ⟨σ, hm, ?_⟩
  intro γ
  let s := Finset.univ.filter (fun j => β (σ j) ≤ γ)
  have he (j : Fin N) : β (σ j) ≤ γ ↔ j.val < s.card :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone (j := j) (a := γ) hm).symm
  refine ⟨s.card, by simpa using Finset.card_le_univ s, he, ?_⟩
  symm
  apply Finset.sum_equiv σ
  · intro j
    simp [he]
  · intro j _
    rfl
