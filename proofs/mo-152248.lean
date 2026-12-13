import OMAStatements.S_mo_152248
import Mathlib

/-!
Iteration preserves untouched registers. Thus both directions of a loop
read the same count and use inverse iterates. Compute the example by induction.
-/

open OMA.S_mo_152248 in
theorem OMA.solution : type_of% @OMA.S_mo_152248.main := by
  have keep {k : ℕ} (i : Fin k) (f : (Fin k → ℤ) → Fin k → ℤ)
      (h : ∀ r, f r i = r i) (n : ℕ) (r : Fin k → ℤ) : f^[n] r i = r i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', h, ih]
  have fixed {k : ℕ} (i : Fin k) (P : SRL k) (h : modifies i P = false) :
      (∀ r, (evalPair P).1 r i = r i) ∧ (∀ r, (evalPair P).2 r i = r i) := by
    induction P with
    | inc j | dec j =>
      simp [modifies] at h
      simp [evalPair, h]
    | seq P Q a b =>
      simp [modifies] at h
      obtain ⟨a₁, a₂⟩ := a h.1
      obtain ⟨b₁, b₂⟩ := b h.2
      constructor <;> intro r
      · exact (b₁ _).trans (a₁ r)
      · exact (a₂ _).trans (b₂ r)
    | loop j P ih =>
      obtain ⟨a, b⟩ := ih h
      constructor <;> intro r <;> rw [evalPair] <;> dsimp only <;> split
      · exact keep i _ a _ _
      · exact keep i _ b _ _
      · exact keep i _ b _ _
      · exact keep i _ a _ _
  constructor
  · intro k P h
    induction P with
    | inc j | dec j =>
      constructor <;> intro r <;> funext i <;> by_cases e : i = j <;> simp [evalPair, e]
    | seq P Q a b =>
      obtain ⟨a₁, a₂⟩ := a h.1
      obtain ⟨b₁, b₂⟩ := b h.2
      constructor <;> intro r
      · exact (congrArg (evalPair P).2 (b₁ _)).trans (a₁ r)
      · exact (congrArg (evalPair Q).1 (a₂ _)).trans (b₂ r)
    | loop i P ih =>
      obtain ⟨a, b⟩ := fixed i P h.2
      have l : Function.LeftInverse (evalPair P).2 (evalPair P).1 := (ih h.1).1
      have m : Function.LeftInverse (evalPair P).1 (evalPair P).2 := (ih h.1).2
      constructor <;> intro r <;> by_cases e : 0 ≤ r i <;>
        simp only [evalPair, e, if_true, if_false, keep i _ a, keep i _ b]
      · exact l.iterate _ _
      · exact m.iterate _ _
      · exact m.iterate _ _
      · exact l.iterate _ _
  · refine ⟨by simp [WellFormed, modifies], ?_⟩
    intro r
    let P := SRL.inc (1 : Fin 2)
    obtain ⟨a, b⟩ := fixed 0 P (by decide)
    have h (n : ℕ) : (evalPair P).1^[n] r 1 = r 1 + n ∧
        (evalPair P).2^[n] r 1 = r 1 - n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change (evalPair P).1^[n] r 1 + 1 = _ ∧ (evalPair P).2^[n] r 1 - 1 = _
        omega
    change (evalPair (SRL.loop 0 P)).1 r 0 + 1 = r 0 + 1 ∧
      (evalPair (SRL.loop 0 P)).1 r 1 = r 1 + r 0
    rw [evalPair]
    dsimp only
    split
    · rw [keep 0 _ a, (h _).1]
      omega
    · rw [keep 0 _ b, (h _).2]
      omega
