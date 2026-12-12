import OMAStatements.S_mo_319179
import Mathlib

/-!
Choose a witness operation and close under it in countably many increasing stages.
-/

theorem OMA.solution : type_of% @OMA.S_mo_319179.main := by
  intro X R h A hA
  choose f hf using h
  let B : ℕ → Set X := Nat.rec A (fun _ s => s ∪ Set.image2 f s s)
  have hc (n : ℕ) : (B n).Countable := by
    induction n with
    | zero => exact hA
    | succ n ih => exact ih.union (ih.image2 ih f)
  have hm : Monotone B := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  refine ⟨⋃ n, B n, Set.countable_iUnion hc, Set.subset_iUnion B 0, ?_⟩
  intro x hx y hy
  obtain ⟨m, hm'⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
  refine ⟨f x y, Set.mem_iUnion.mpr ⟨max m n + 1, Or.inr ?_⟩, hf x y⟩
  exact ⟨x, hm (le_max_left m n) hm', y, hm (le_max_right m n) hn, rfl⟩
