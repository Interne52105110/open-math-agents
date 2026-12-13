import OMAStatements.S_mo_489440
import Mathlib

/-!
Primitive recursion computes both prefix operations.
Use induction for their zero tests and unpair the final input.
-/

open OMA.S_mo_489440 in
theorem OMA.solution : type_of% @OMA.S_mo_489440.main := by
  constructor
  · intro g hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h : Primrec₂ (fun x (p : ℕ × ℕ) => p.2 + g x p.1) :=
        Primrec.nat_add.comp₂ (Primrec.snd.comp₂ Primrec₂.right)
          (hg.comp₂ Primrec₂.left (Primrec.fst.comp₂ Primrec₂.right))
      apply (Primrec.nat_rec (Primrec.const 0) h).of_eq
      intro x n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (· + g x n) ih
    · have h : Primrec₂ (fun x (p : ℕ × ℕ) => p.2 * g x p.1) :=
        Primrec.nat_mul.comp₂ (Primrec.snd.comp₂ Primrec₂.right)
          (hg.comp₂ Primrec₂.left (Primrec.fst.comp₂ Primrec₂.right))
      apply (Primrec.nat_rec (Primrec.const 1) h).of_eq
      intro x n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (· * g x n) ih
    · intro x n
      induction n with
      | zero => simp [bAll]
      | succ n ih =>
        simp [bAll, ih]
        constructor
        · rintro ⟨hl, he⟩ i hi
          exact (lt_or_eq_of_le hi).elim (hl i) (fun h => h.symm ▸ he)
        · exact fun h => ⟨fun i hi => h i hi.le, h n le_rfl⟩
    · intro x n
      induction n with
      | zero => simp [bEx]
      | succ n ih =>
        rw [bEx, Nat.mul_eq_zero, ih]
        constructor
        · rintro (⟨i, hi, he⟩ | he)
          · exact ⟨i, by omega, he⟩
          · exact ⟨n, by omega, he⟩
        · rintro ⟨i, hi, he⟩
          by_cases h : i = n
          · exact Or.inr (h ▸ he)
          · exact Or.inl ⟨i, by omega, he⟩
  · intro g hg
    refine ⟨Nat.unpaired g, Primrec₂.unpaired.mpr hg, fun h n => h _ _, ?_⟩
    intro h x y
    simpa [Nat.unpaired] using h (Nat.pair x y)
