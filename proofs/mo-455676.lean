import OMAStatements.S_mo_455676
import Mathlib

/-!
The children of the `m` parents split into those of type 1 and those of type 2, so the two
counts add up to `m`; with `n > 0` this is less than `m + n`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child
  have h : (Finset.univ.filter (fun i => child i = true)).card
      + (Finset.univ.filter (fun i => child i = false)).card = m := by
    have h2 : (Finset.univ.filter (fun i => child i = false))
        = Finset.univ.filter (fun i => ¬ child i = true) := by
      ext i
      simp
    rw [h2, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  refine ⟨h, fun hn => ?_⟩
  omega
