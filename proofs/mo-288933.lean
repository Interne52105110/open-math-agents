import OMAStatements.S_mo_288933
import Mathlib

/-!
For n at least 5 the set S n is infinite: the closed formulas all i (var i = var i) have
length 5 and are pairwise distinct. So no equivalence S n ≃ Fin d exists, and neither
fraction has a value.
-/

open OMA.S_mo_288933 in
theorem OMA.solution : type_of% @OMA.S_mo_288933.main := by
  intro I E n hn
  have hinf : ∀ d : ℕ, ¬ Counts (S n) d := by
    rintro d ⟨e⟩
    have hfin : Finite ↥(S n) := Finite.of_equiv _ e.symm
    let φ : ℕ → ↥(S n) := fun i =>
      ⟨Formula.all i (Formula.eq (Term.var i) (Term.var i)), by
        show _ ∧ _
        constructor
        · simp [Formula.free, Term.free]
        · simp only [Formula.length, Term.length]
          omega⟩
    have hφ : Function.Injective φ := by
      intro i j h
      have h' : Formula.all i (Formula.eq (Term.var i) (Term.var i)) =
          Formula.all j (Formula.eq (Term.var j) (Term.var j)) := congrArg Subtype.val h
      injection h' with h1
    have hi : Infinite ↥(S n) := Infinite.of_injective φ hφ
    exact not_finite ↥(S n)
  refine ⟨?_, ?_⟩
  · rintro ⟨x, a, d, -, hd, -, -⟩
    exact hinf d hd
  · rintro ⟨x, a, b, d, -, -, hd, -, -⟩
    exact hinf d hd
