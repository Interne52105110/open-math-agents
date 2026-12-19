import OMAStatements.S_mo_431956
import Mathlib

/-!
Invert each shift on its supported half-line.
A constant nonzero sequence witnesses the failure of surjectivity at the origin.
-/

open OMA.S_mo_431956 in
theorem OMA.solution : type_of% @OMA.S_mo_431956.main := by
  intro K _ u hu
  have hx : ∀ a : A K, X a = O ↔ ∃ p, a = Y p := by
    intro a
    constructor
    · intro h
      refine ⟨fun i => a (i-1), ?_⟩
      funext i n
      have e := congrFun (congrFun h (i+1)) n
      simp [X, O] at e
      simp [Y]
      grind
    · rintro ⟨p, rfl⟩
      funext i n
      simp [X, Y, O]
      grind
  have hy : ∀ a : A K, Y a = O ↔ ∃ p, a = X p := by
    intro a
    constructor
    · intro h
      refine ⟨fun i => a (i+1), ?_⟩
      funext i n
      have e := congrFun (congrFun h (i-1)) n
      simp [Y, O] at e
      simp [X]
      grind
    · rintro ⟨p, rfl⟩
      funext i n
      simp [Y, X, O]
      grind
  have hz : shift (z : B K) = z := by
    funext n
    cases n <;> rfl
  have hn : ∀ p : B K, (fun _ => u) ≠ shift p := fun p h => hu (congrFun h 0)
  refine ⟨?_, ?_, hx, hy, ⟨fun _ => u, z, hz, fun ⟨p,h,_⟩ => hn p h⟩,
    ⟨z, fun _ => u, hz, fun ⟨p,_,h⟩ => hn p h⟩, ?_⟩
  · intro c
    constructor
    · intro h
      refine ⟨fun i => c (i+1), fun i => c (i-1), ?_⟩
      funext i n
      simp [OMA.S_mo_431956.first, X]
      grind
    · rintro ⟨a,b,rfl⟩ j
      simp [OMA.S_mo_431956.first, X]
  · intro a b
    rw [show (∃ p q, a = Y p ∧ b = X q) ↔ X a = O ∧ Y b = O by
      rw [hx, hy]; grind]
    simp only [funext_iff, OMA.S_mo_431956.first, X, Y, O]
    grind
  · intro a
    constructor
    · intro h
      refine ⟨fun n => a (n+1), ?_⟩
      funext n
      cases n
      · exact h
      · rfl
    · rintro ⟨b,rfl⟩
      rfl
