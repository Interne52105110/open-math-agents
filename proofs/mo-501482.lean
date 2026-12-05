import OMAStatements.S_mo_501482
import Mathlib

/-!
Witness f x = (x, x.1 && x.2). The two projection squares are adjointable with the lower adjoints
a ↦ (a,false) and a ↦ (false,a) (finite checks). For the identity square, the left adjoint of id is
id, and the left adjoint r of Prod.fst satisfies r a ≤ (a,false); at a = (true,true) this forces
f (true,true) = ((true,true),true) ≤ ((true,true),false), which is false.
-/

theorem OMA.solution : type_of% @OMA.S_mo_501482.main := by
  refine ⟨fun x => (x, x.1 && x.2), ?_, ?_, ?_, ?_⟩
  · intro a b hab
    revert a b
    decide
  · refine ⟨funext fun _ => rfl, fun a => (a, false), fun a => ((a, false), false), ?_, ?_, ?_⟩
    · unfold GaloisConnection
      decide
    · unfold GaloisConnection
      decide
    · funext a
      cases a <;> rfl
  · refine ⟨funext fun _ => rfl, fun a => (false, a), fun a => ((false, a), false), ?_, ?_, ?_⟩
    · unfold GaloisConnection
      decide
    · unfold GaloisConnection
      decide
    · funext a
      cases a <;> rfl
  · rintro ⟨-, l, r, hl, hr, h⟩
    have h1 : l (true, true) ≤ (true, true) := (hl (true, true) (true, true)).2 le_rfl
    have h2 : (true, true) ≤ l (true, true) := (hl (true, true) (l (true, true))).1 le_rfl
    have h12 : l (true, true) = (true, true) := le_antisymm h1 h2
    have h3 : r (true, true) ≤ ((true, true), false) :=
      (hr (true, true) ((true, true), false)).2 le_rfl
    have h4 := congrFun h (true, true)
    simp only [Function.comp_apply, id, h12] at h4
    rw [← h4] at h3
    exact absurd h3 (by decide)
