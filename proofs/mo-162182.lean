import OMAStatements.S_mo_162182
import Mathlib

/-!
Iterating the shift translates the support until truncation.
The inverse reads the terminal coordinate and places it at zero.
-/

open OMA.S_mo_162182 in
theorem OMA.solution : type_of% @OMA.S_mo_162182.main := by
  intro V z r
  have hp : ∀ f : Nat → V, (∀ i, r < i → f i = z) → ∀ n i,
      power z r f n i = if n ≤ i ∧ i ≤ r then f (i-n) else z := by
    intro f hf n
    induction n with
    | zero =>
      intro i
      simp [power]
      grind
    | succ n ih =>
      intro i
      rw [power, mulH, ih]
      split_ifs <;> grind
  let L : slice z r 0 → slice z r r := fun f =>
    ⟨power z r f.val r, by
      intro i hi
      rw [hp _ (fun j hj => f.property j (.inr hj)), if_neg (by omega)]⟩
  let I : slice z r r → slice z r 0 := fun g =>
    ⟨fun i => if i = 0 then g.val r else z, by
      intro i hi
      exact if_neg (by omega)⟩
  refine ⟨hp, L, I, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    funext i
    dsimp [I, L]
    rw [hp _ (fun j hj => f.property j (.inr hj))]
    have h := f.property i
    split_ifs <;> grind
  · intro g
    apply Subtype.ext
    funext i
    change power z r (I g).val r i = g.val i
    rw [hp _ (fun j hj => (I g).property j (.inr hj))]
    dsimp [I]
    have h := g.property i
    split_ifs <;> grind
