import OMAStatements.S_mo_224341
import Mathlib

/-!
The diagonal terms cancel for every sign pair. Equal signs contribute
twice b and opposite signs contribute its negative.
-/

open OMA.S_mo_224341 in
theorem OMA.solution : type_of% @OMA.S_mo_224341.main := by
  intro a b
  have hf : ∀ v, form a b v = if v.1 = v.2 then 2*b else -(2*b) := by
    rintro ⟨x, y⟩
    cases x <;> cases y <;> norm_num [form, sign]
  rcases lt_trichotomy b 0 with h | h | h
  · have hc : count a b =
        (Finset.univ.filter (fun v : Bool × Bool => v.1 ≠ v.2)).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro v _
      rw [hf]
      split <;> grind
    rw [hc]
    exact ⟨by decide, fun _ => by decide⟩
  · subst b
    have hc : count a 0 = (Finset.univ : Finset (Bool × Bool)).card := by
      simp [count, hf]
    rw [hc]
    exact ⟨by decide, fun hn => (hn rfl).elim⟩
  · have hc : count a b =
        (Finset.univ.filter (fun v : Bool × Bool => v.1 = v.2)).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro v _
      rw [hf]
      split <;> grind
    rw [hc]
    exact ⟨by decide, fun _ => by decide⟩
