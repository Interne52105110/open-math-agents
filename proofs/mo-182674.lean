import OMAStatements.S_mo_182674
import Mathlib

/-!
`ℚ(ζ)` is a `257`-th cyclotomic extension of `ℚ`, and the cyclotomic polynomial is irreducible
over `ℚ`, so `IsCyclotomicExtension.autEquivPow` identifies the automorphism group with
`(ZMod 257)ˣ`, which is cyclic (units of a finite field) of order `φ(257) = 256`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_182674.main := by
  intro ζ hζ
  have hp : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have hne : NeZero 257 := ⟨by norm_num⟩
  have halg : IsAlgebraic ℚ ζ :=
    ((hζ.isIntegral (by norm_num)).tower_top (A := ℚ)).isAlgebraic
  have hcyc : IsCyclotomicExtension {257} ℚ (IntermediateField.adjoin ℚ {ζ}) := by
    change IsCyclotomicExtension {257} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  have hirr : Irreducible (Polynomial.cyclotomic 257 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by norm_num)
  have e := IsCyclotomicExtension.autEquivPow (IntermediateField.adjoin ℚ {ζ}) hirr
  refine ⟨isCyclic_of_surjective e.symm e.symm.surjective, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  exact (ZMod.card_units_eq_totient 257).trans (Nat.totient_prime hp.out)
