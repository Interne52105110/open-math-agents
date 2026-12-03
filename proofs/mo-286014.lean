import OMAStatements.S_mo_286014
import Mathlib

/-!
Substituting clamped words commutes with evaluation. In a bounded lattice the clamped words
evaluate to the original values, which gives one direction. Conversely, for an arbitrary
lattice and assignment V, put a = V(bot) meet V(top) and b = V(bot) join V(top); the interval
[a, b] is a bounded lattice, and sending each generator x to a join (x meet b) makes every word
evaluate in [a, b] to the value of its clamped version under V.
-/

open OMA.S_mo_286014 in
theorem OMA.solution : type_of% @OMA.S_mo_286014.main := by
  intro n rels s t
  have hE : ∀ (L : Type) [Lattice L] (c : BoundedVar n → Word (BoundedVar n))
      (V : BoundedVar n → L) (w : Word (BoundedVar n)),
      (w.substitute c).eval V = w.eval (fun x => (c x).eval V) := by
    intro L _ c V w
    induction w with
    | var i => rfl
    | meet p q ih1 ih2 => simp only [Word.substitute, Word.eval, ih1, ih2]
    | join p q ih1 ih2 => simp only [Word.substitute, Word.eval, ih1, ih2]
  constructor
  · intro hB L _ V hV
    let a := V none ⊓ V (some none)
    let b := V none ⊔ V (some none)
    have hab : a ≤ b := inf_le_sup
    have _ : Fact (a ≤ b) := ⟨hab⟩
    let v' : Fin n → Set.Icc a b := fun i =>
      ⟨a ⊔ (V (some (some i)) ⊓ b), le_sup_left, sup_le hab inf_le_right⟩
    have hC : ∀ x : Option (Option (Fin n)),
        ((boundedVal v' x : Set.Icc a b) : L) = (clamp x).eval V := by
      intro x
      match x with
      | none => rfl
      | some none => rfl
      | some (some i) => rfl
    have hD : ∀ w : Word (BoundedVar n),
        ((w.eval (boundedVal v') : Set.Icc a b) : L) = (w.substitute clamp).eval V := by
      intro w
      rw [hE]
      induction w with
      | var x => exact hC x
      | meet p q ih1 ih2 => simp only [Word.eval, Set.Icc.coe_inf, ih1, ih2]
      | join p q ih1 ih2 => simp only [Word.eval, Set.Icc.coe_sup, ih1, ih2]
    have key := hB (Set.Icc a b) v' (fun p hp => Subtype.ext (by
      rw [hD, hD]
      exact hV _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
    have key2 := congrArg Subtype.val key
    rw [hD, hD] at key2
    exact key2
  · intro hC L _ _ v hv
    have hc : ∀ x : Option (Option (Fin n)),
        (clamp x).eval (boundedVal v) = boundedVal v x := by
      intro x
      match x with
      | none => simp [clamp, Word.eval, boundedVal]
      | some none => simp [clamp, Word.eval, boundedVal]
      | some (some i) => simp [clamp, Word.eval, boundedVal]
    have hS : ∀ w : Word (BoundedVar n),
        (w.substitute clamp).eval (boundedVal v) = w.eval (boundedVal v) := by
      intro w
      rw [hE]
      congr 1
      funext x
      exact hc x
    have key := hC L (boundedVal v) (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      show (q.1.substitute clamp).eval _ = (q.2.substitute clamp).eval _
      rw [hS, hS]
      exact hv q hq)
    rw [hS, hS] at key
    exact key
