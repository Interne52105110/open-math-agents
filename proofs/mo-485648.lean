import OMAStatements.S_mo_485648
import Mathlib

/-!
Choose a covering chain for each point. Two antichain points on the same chain coincide.
-/

theorem OMA.solution : type_of% @OMA.S_mo_485648.main := by
  have aux (P : Type) [PartialOrder P] (C A : Set P)
      (hc : IsChain (· ≤ ·) C) (ha : IsAntichain (· ≤ ·) A) : (C ∩ A).Subsingleton := by
    intro x hx y hy
    by_contra h
    rcases hc hx.1 hy.1 h with h' | h'
    · exact ha hx.2 hy.2 h h'
    · exact ha hy.2 hx.2 (Ne.symm h) h'
  refine ⟨aux, ?_⟩
  intro P _ k C hc h A ha
  choose f hf using h
  have hi : Function.Injective (fun x : A => f x.val) := by
    intro x y he
    change f x.val = f y.val at he
    apply Subtype.ext
    exact aux P _ _ (hc (f y.val)) ha ⟨he ▸ hf x.val, x.property⟩ ⟨hf y.val, y.property⟩
  simpa using Fintype.card_le_of_injective _ hi
