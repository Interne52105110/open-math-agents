import OMAStatements.S_mo_294628
import Mathlib

/-!
Pull each test back to any later stage by continuity.
Intersect a finite list at a common stage and apply density there.
-/

open OMA.S_mo_294628 in
theorem OMA.solution : type_of% @OMA.S_mo_294628.main := by
  intro D A B j f dense W hw hex
  obtain ⟨x,hx⟩ := hex
  obtain ⟨L, hL, hW⟩ := hw x hx
  have lift : ∀ (t : Test D) (n : Nat), t.n ≤ n →
      ∃ U, D.Op n U ∧ ∀ s : Section D, U (s.val n) ↔ t.U (s.val t.n) := by
    intro t n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨t.U, t.op, fun _ => Iff.rfl⟩
    | succ n _ ih =>
      obtain ⟨U,hu,e⟩ := ih
      refine ⟨_, D.cont n U hu, fun s => ?_⟩
      rw [s.compat, e]
  have aux : ∀ l : List (Test D), ∃ n U, D.Op n U ∧
      ∀ s : Section D, U (s.val n) ↔ passes s l := by
    intro l
    induction l with
    | nil => exact ⟨0, _, D.all 0, by simp [passes]⟩
    | cons t l ih =>
      obtain ⟨m,U,hu,e⟩ := ih
      obtain ⟨V,hv,g⟩ := lift t (max t.n m) (le_max_left _ _)
      obtain ⟨Z,hz,k⟩ := lift ⟨m,U,hu⟩ (max t.n m) (le_max_right _ _)
      refine ⟨_, _, D.inter _ _ _ hv hz, fun s => ?_⟩
      rw [g, k]
      change (_ ∧ U (s.val m)) ↔ _
      rw [e]
      simp [passes]
  obtain ⟨n,U,hu,e⟩ := aux L
  obtain ⟨a,ha⟩ := dense n U hu ⟨_, (e _).mpr hL⟩
  exact ⟨a, hW _ ((e _).mp ha)⟩
