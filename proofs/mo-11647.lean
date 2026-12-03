import OMAStatements.S_mo_11647
import Mathlib

/-!
The condition `x = a` is expressed by the formula `x < a + 1 ∧ ¬ x < a`. A finite set of numbers
(or of pairs) is then described by the disjunction of the formulas of its elements, built by
induction on the finite set. For the last claim the vertex formula is `x < n`, and the edge formula
is the one describing the finite set of pairs of values `(i, j)` with `R i j`.
-/

open OMA.S_mo_11647 in
theorem OMA.solution : type_of% @OMA.S_mo_11647.main := by
  have h1 : ∀ A : Finset ℕ, ∃ p : Formula Unit, ∀ x, p.Holds (one x) ↔ x ∈ A := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨Formula.falsum, fun x => by simp [Formula.Holds]⟩
    | @insert a s _ ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨Formula.disj (Formula.conj (Formula.ltNum () (a + 1))
        (Formula.neg (Formula.ltNum () a))) p, fun x => ?_⟩
      simp only [Formula.Holds, hp, Finset.mem_insert, one]
      constructor
      · rintro (⟨u1, u2⟩ | h)
        · left
          omega
        · right
          exact h
      · rintro (h | h)
        · left
          omega
        · right
          exact h
  have h2 : ∀ E : Finset (ℕ × ℕ), ∃ q : Formula Bool,
      ∀ x y, q.Holds (two x y) ↔ (x, y) ∈ E := by
    intro E
    induction E using Finset.induction_on with
    | empty => exact ⟨Formula.falsum, fun x y => by simp [Formula.Holds]⟩
    | @insert a s _ ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨Formula.disj (Formula.conj
        (Formula.conj (Formula.ltNum false (a.1 + 1)) (Formula.neg (Formula.ltNum false a.1)))
        (Formula.conj (Formula.ltNum true (a.2 + 1)) (Formula.neg (Formula.ltNum true a.2)))) q,
        fun x y => ?_⟩
      simp only [Formula.Holds, hq, Finset.mem_insert, two, Prod.ext_iff]
      constructor
      · rintro (⟨⟨u1, u2⟩, u3, u4⟩ | h)
        · left
          constructor <;> omega
        · right
          exact h
      · rintro (⟨u1, u2⟩ | h)
        · left
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
        · right
          exact h
  refine ⟨h1, h2, ?_⟩
  intro n R
  classical
  obtain ⟨q, hq⟩ := h2 ((Finset.univ.filter (fun ij : Fin n × Fin n => R ij.1 ij.2)).image
    (fun ij => (ij.1.val, ij.2.val)))
  refine ⟨Formula.ltNum () n, q, fun x => ?_, fun i j => ?_⟩
  · simp [Formula.Holds, one]
  · rw [hq]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
      Prod.exists]
    constructor
    · rintro ⟨a, b, hR, ha, hb⟩
      have ha' : a = i := Fin.ext ha
      have hb' : b = j := Fin.ext hb
      rw [← ha', ← hb']
      exact hR
    · intro h
      exact ⟨i, j, h, rfl, rfl⟩
