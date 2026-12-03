import OMAStatements.S_mo_499664
import Mathlib

/-!
Every ring automorphism of a field over `ZMod p` is `ZMod p`-linear (ring maps out of `ZMod p`
are unique), so `K ≃+* K` is in bijection with `Gal(K/ZMod p)`, whose order is the degree
because finite extensions of finite fields are Galois. Hence `|K| = p ^ #Aut(K)`. An isomorphism
of automorphism groups gives equal degrees, hence equal cardinalities, hence isomorphic fields;
conversely a field isomorphism conjugates automorphisms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_499664.main := by
  intro p _ K L _ _ _ _ _ _
  have cK : Nat.card (K ≃+* K) = Module.finrank (ZMod p) K := by
    have eK : (K ≃+* K) ≃ (K ≃ₐ[ZMod p] K) :=
      { toFun := fun e => AlgEquiv.ofRingEquiv (f := e) (fun x => DFunLike.congr_fun
          (Subsingleton.elim ((e : K →+* K).comp (algebraMap (ZMod p) K))
            (algebraMap (ZMod p) K)) x)
        invFun := fun e => e.toRingEquiv
        left_inv := fun e => by ext x; rfl
        right_inv := fun e => by ext x; rfl }
    rw [Nat.card_congr eK, IsGalois.card_aut_eq_finrank]
  have cL : Nat.card (L ≃+* L) = Module.finrank (ZMod p) L := by
    have eL : (L ≃+* L) ≃ (L ≃ₐ[ZMod p] L) :=
      { toFun := fun e => AlgEquiv.ofRingEquiv (f := e) (fun x => DFunLike.congr_fun
          (Subsingleton.elim ((e : L →+* L).comp (algebraMap (ZMod p) L))
            (algebraMap (ZMod p) L)) x)
        invFun := fun e => e.toRingEquiv
        left_inv := fun e => by ext x; rfl
        right_inv := fun e => by ext x; rfl }
    rw [Nat.card_congr eL, IsGalois.card_aut_eq_finrank]
  refine ⟨by rw [cK, FiniteField.pow_finrank_eq_card], ⟨fun ⟨φ⟩ => ?_, fun ⟨e⟩ => ?_⟩⟩
  · have h1 : Module.finrank (ZMod p) K = Module.finrank (ZMod p) L := by
      rw [← cK, ← cL]
      exact Nat.card_congr φ.toEquiv
    have h2 : Fintype.card K = Fintype.card L := by
      rw [← FiniteField.pow_finrank_eq_card p K, ← FiniteField.pow_finrank_eq_card p L, h1]
    exact ⟨FiniteField.ringEquivOfCardEq h2⟩
  · exact ⟨
      { toFun := fun σ => (e.symm.trans σ).trans e
        invFun := fun τ => (e.trans τ).trans e.symm
        left_inv := fun σ => by
          ext x
          simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
        right_inv := fun τ => by
          ext x
          simp only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
        map_mul' := fun σ τ => by
          ext x
          simp only [RingAut.mul_apply, RingEquiv.trans_apply,
            RingEquiv.symm_apply_apply] }⟩
