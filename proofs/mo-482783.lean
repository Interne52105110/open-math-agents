import OMAStatements.S_mo_482783
import Mathlib

/-!
A constant map works on a one-point set. Conversely f of the empty set gives an element, and with
U = {{a}, s} for a ∈ s the multiplication law gives a = f {a, f s}. Taking s = {x, y} with
x ≠ y shows f {x, y} ≠ x; then with z = f {x, y} we get x = f {x, z} with z ≠ x, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_482783.main := by
  intro X
  constructor
  · rintro ⟨f, h1, h2⟩
    have key : ∀ (a : X) (s : Set X), a ∈ s → a = f {a, f s} := by
      intro a s ha
      have e := h2 {{a}, s}
      rw [Set.sInter_pair, Set.inter_eq_left.2 (Set.singleton_subset_iff.2 ha), Set.image_pair,
        h1] at e
      exact e
    have L : ∀ x y : X, x ≠ y → f {x, y} ≠ x := by
      intro x y hxy hfx
      have e := key y {x, y} (Set.mem_insert_of_mem _ (Set.mem_singleton y))
      rw [hfx, Set.pair_comm, hfx] at e
      exact hxy e.symm
    refine ⟨⟨f ∅⟩, ⟨fun x y => ?_⟩⟩
    by_contra hxy
    have e := key x {x, y} (Set.mem_insert x _)
    exact L x (f {x, y}) (fun h => L x y hxy h.symm) e.symm
  · rintro ⟨⟨x0⟩, hs⟩
    exact ⟨fun _ => x0, fun x => @Subsingleton.elim X hs x0 x, fun _ => rfl⟩
