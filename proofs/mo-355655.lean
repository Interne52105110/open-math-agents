import OMAStatements.S_mo_355655
import Mathlib

/-!
Choose one missing point per set. Avoid all exceptional first coordinates on these fibers, then use induction on the slices.
-/

open OMA.S_mo_355655 in
theorem OMA.solution : type_of% @OMA.S_mo_355655.main := by
  intro K avoid
  constructor
  · intro n
    induction n with
    | zero =>
      intro V _ h
      refine ⟨(), fun i => ?_⟩
      obtain ⟨x, hx⟩ := h i
      cases x
      exact hx
    | succ n ih =>
      intro V h h'
      choose x hx using h'
      have roots (i : Nat) := (h i).2 (x i).2 ⟨(x i).1, hx i⟩
      choose r hr using roots
      obtain ⟨a, ha⟩ := avoid r
      obtain ⟨y, hy⟩ := ih (fun i z => V i (a,z)) (fun i => (h i).1 a)
        (fun i => ⟨(x i).2, fun hv => by
          obtain ⟨j, hj⟩ := hr i a hv
          exact ha i j hj⟩)
      exact ⟨(a,y), hy⟩
  · intro n S
    obtain ⟨a, ha⟩ := avoid (fun _ _ => S.1)
    exact ⟨S.1, rfl, (a,S.2), ha 0 0⟩
