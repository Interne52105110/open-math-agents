import OMAStatements.S_mo_512638
import Mathlib

/-!
Choose one point in each block. A common representative contradicts
disjointness whenever the blocks are distinct.
-/

theorem OMA.solution : type_of% @OMA.S_mo_512638.main := by
  intro A P hn _ hd
  choose f hf using fun s : P => hn s.val s.property
  refine ⟨f, ?_, hf⟩
  intro s t h
  by_contra hne
  have dis : Disjoint s.val t.val := hd s.property t.property (mt Subtype.ext hne)
  exact Set.disjoint_left.mp dis (hf s) (h.symm ▸ hf t : f s ∈ t.val)
