import OMAStatements.S_mo_311050
import Mathlib

/-!
Both additive groups are vector spaces over the common prime field (ℚ or ZMod p), which is
countable. An uncountable vector space over a countable field has a basis whose index set has
the same cardinality as the space (the space is in bijection with the finitely supported
functions on the basis, of cardinality max of the two). Equal cardinalities thus give
bases of equal cardinality, hence a linear equivalence, hence an additive one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_311050.main := by
  have aux : ∀ (F : Type) [Field F] [Countable F] (V : Type) [AddCommGroup V] [Module F V],
      Uncountable V → Cardinal.mk (Module.Basis.ofVectorSpaceIndex F V) = Cardinal.mk V := by
    intro F _ _ V _ _ hV
    let b := Module.Basis.ofVectorSpace F V
    have h1 : Cardinal.mk V = Cardinal.mk (Module.Basis.ofVectorSpaceIndex F V →₀ F) :=
      Cardinal.mk_congr b.repr.toEquiv
    have hinf : Infinite (Module.Basis.ofVectorSpaceIndex F V) := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      have hc : Countable V := b.repr.toEquiv.injective.countable
      exact not_countable hc
    rw [h1, Cardinal.mk_finsupp_of_infinite, max_eq_left]
    exact Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _)
  have key : ∀ (F : Type) [Field F] [Countable F] (V W : Type) [AddCommGroup V]
      [AddCommGroup W] [Module F V] [Module F W], Uncountable V → Uncountable W →
      Cardinal.mk V = Cardinal.mk W → Nonempty (V ≃ₗ[F] W) := by
    intro F _ _ V W _ _ _ _ hV hW h
    obtain ⟨σ⟩ := Cardinal.eq.mp ((aux F V hV).trans (h.trans (aux F W hW).symm))
    exact ⟨(Module.Basis.ofVectorSpace F V).equiv (Module.Basis.ofVectorSpace F W) σ⟩
  intro K L _ _ hK hL hc
  constructor
  · rintro ⟨e⟩
    exact Cardinal.mk_congr e.toEquiv
  · intro hcard
    rcases CharP.char_is_prime_or_zero (R := K) (ringChar K) with hp | h0
    · have i1 : Fact (ringChar K).Prime := ⟨hp⟩
      have i2 : NeZero (ringChar K) := ⟨hp.ne_zero⟩
      have i3 : CharP L (ringChar K) := ringChar.of_eq hc.symm
      let a1 : Algebra (ZMod (ringChar K)) K := ZMod.algebra K _
      let a2 : Algebra (ZMod (ringChar K)) L := ZMod.algebra L _
      obtain ⟨e⟩ := key (ZMod (ringChar K)) K L hK hL hcard
      exact ⟨e.toAddEquiv⟩
    · have i1 : CharP K 0 := ringChar.of_eq h0
      have i2 : CharP L 0 := ringChar.of_eq (hc.symm.trans h0)
      have i3 : CharZero K := CharP.charP_to_charZero K
      have i4 : CharZero L := CharP.charP_to_charZero L
      obtain ⟨e⟩ := key ℚ K L hK hL hcard
      exact ⟨e.toAddEquiv⟩
