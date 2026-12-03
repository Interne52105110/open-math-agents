import OMAStatements.S_mo_375541
import Mathlib

/-!
Part 1: strong induction on the size sum, unfolding one step of `conwayLE` and closing
each of the nine constructor cases by `omega` on the integer values.
Part 2: the iterates of `left` (resp. `right`) on `zero` have value `n` (resp. `-n`).
Part 3: induction on the number of steps, following the definition of `build`.
-/

open OMA.S_mo_375541 in
theorem OMA.solution : type_of% @OMA.S_mo_375541.main := by
  have sl : ∀ a : Game, sizeOf (Game.left a) = 1 + sizeOf a := fun a => Game.left.sizeOf_spec a
  have sr : ∀ a : Game, sizeOf (Game.right a) = 1 + sizeOf a := fun a => Game.right.sizeOf_spec a
  have hpos : ∀ g : Game, 1 ≤ sizeOf g := by
    intro g
    cases g with
    | zero => exact le_of_eq Game.zero.sizeOf_spec.symm
    | left a => rw [sl]; omega
    | right a => rw [sr]; omega
  have key : ∀ N : ℕ, ∀ g h : Game, sizeOf g + sizeOf h ≤ N →
      (conwayLE g h ↔ value g ≤ value h) := by
    intro N
    induction N with
    | zero =>
      intro g h hs
      have := hpos g
      have := hpos h
      omega
    | succ N ih =>
      intro g h hs
      cases g with
      | zero =>
        cases h with
        | zero => simp only [conwayLE, value, true_iff]; omega
        | left b => simp only [conwayLE, value, true_iff]; omega
        | right b =>
          have := sr b
          have := hpos Game.zero
          simp only [conwayLE]
          rw [ih _ _ (by omega)]
          simp only [value]
          omega
      | left a =>
        cases h with
        | zero =>
          have := sl a
          have := hpos Game.zero
          simp only [conwayLE]
          rw [ih _ _ (by omega)]
          simp only [value]
          omega
        | left b =>
          have := sl a
          have := sl b
          simp only [conwayLE]
          rw [ih _ _ (by omega)]
          simp only [value]
          omega
        | right b =>
          have := sl a
          have := sr b
          simp only [conwayLE]
          rw [ih _ _ (by omega), ih _ _ (by omega)]
          simp only [value]
          omega
      | right a =>
        cases h with
        | zero => simp only [conwayLE, value, true_iff]; omega
        | left b => simp only [conwayLE, value, true_iff]; omega
        | right b =>
          have := sr a
          have := sr b
          simp only [conwayLE]
          rw [ih _ _ (by omega)]
          simp only [value]
          omega
  have hl : ∀ n : ℕ, value ((fun g => Game.left g)^[n] Game.zero) = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', value, ih]; omega
  have hr : ∀ n : ℕ, value ((fun g => Game.right g)^[n] Game.zero) = -(n : ℤ) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', value, ih]; omega
  refine ⟨fun g h => key _ g h le_rfl, ?_, ?_⟩
  · intro z
    rcases z with (_ | n) | n
    · rfl
    · show value ((fun g => Game.left g)^[n + 1] Game.zero) = _
      rw [hl]
      rfl
    · show value ((fun g => Game.right g)^[n + 1] Game.zero) = _
      rw [hr, Int.negSucc_eq]
      omega
  · intro acc k
    induction k with
    | zero =>
      intro n h
      rw [Function.iterate_zero, id] at h
      subst h
      exact PlaysToOne.stop
    | succ k ih =>
      intro n h
      rw [Function.iterate_succ_apply] at h
      by_cases h1 : n = 1
      · subst h1
        rw [build, if_pos rfl]
        exact PlaysToOne.stop
      · have ih' := ih _ h
        by_cases h2 : n % 2 = 0
        · simp only [build, if_neg h1, if_pos h2]
          exact PlaysToOne.even h1 h2 ih'
        · simp only [build, if_neg h1, if_neg h2]
          exact PlaysToOne.odd h1 h2 ih'
