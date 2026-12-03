import OMAStatements.S_mo_384023
import Mathlib

/-!
Residual finiteness: a nontrivial `g` moves some `x`; restrict to the (finite, normal) normal
closure `L` of `K(x)`; the kernel of `H → Gal(L/K)` has finite index and does not contain `g`.
Hopfian (Malcev): homomorphisms from the finitely generated `H` to a finite quotient form a
finite set, on which precomposition with a surjective `f` is injective hence surjective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_384023.main := by
  intro K _ H hH
  have hRF : OMA.S_mo_384023.IsResiduallyFinite H := by
    intro g hg
    have hg' : (g : OMA.S_mo_384023.AbsoluteGaloisGroup K) ≠ 1 := fun h => hg (Subtype.ext h)
    obtain ⟨x, hx⟩ : ∃ x : AlgebraicClosure K,
        (g : OMA.S_mo_384023.AbsoluteGaloisGroup K) x ≠ x := by
      by_contra hcon
      rw [not_exists] at hcon
      exact hg' (AlgEquiv.ext fun y => not_not.mp (hcon y))
    have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    have : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
      IntermediateField.adjoin.finiteDimensional hint
    let L := IntermediateField.normalClosure K (IntermediateField.adjoin K {x}) (AlgebraicClosure K)
    have hxL : x ∈ L :=
      IntermediateField.le_normalClosure _ (IntermediateField.mem_adjoin_simple_self K x)
    let ρ : H →* (L ≃ₐ[K] L) := (AlgEquiv.restrictNormalHom L).comp H.subtype
    refine ⟨ρ.ker, inferInstance, ?_, ?_⟩
    · exact Finite.of_injective _ (QuotientGroup.kerLift_injective ρ)
    · intro h1
      rw [QuotientGroup.eq_one_iff, MonoidHom.mem_ker] at h1
      apply hx
      have h2 : AlgEquiv.restrictNormalHom L (g : OMA.S_mo_384023.AbsoluteGaloisGroup K) = 1 := h1
      refine (AlgEquiv.restrictNormalHom_apply L
        (g : OMA.S_mo_384023.AbsoluteGaloisGroup K) ⟨x, hxL⟩).symm.trans ?_
      rw [h2]
      rfl
  refine ⟨hRF, ?_⟩
  intro f hf
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  obtain ⟨N, hN, hfin, hgN⟩ := hRF g hne
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp hH
  have : Finite S := hSfin.to_subtype
  have : Finite (H →* H ⧸ N) :=
    Finite.of_injective (fun φ : H →* H ⧸ N => fun s : S => φ s)
      (fun φ ψ h => MonoidHom.eq_of_eqOn_dense hS (fun s hs => congrFun h ⟨s, hs⟩))
  let c : (H →* H ⧸ N) → (H →* H ⧸ N) := fun φ => φ.comp f
  have hc : Function.Injective c := fun φ ψ h => (MonoidHom.cancel_right hf).mp h
  obtain ⟨φ, hφ⟩ := (Finite.injective_iff_surjective.mp hc) (QuotientGroup.mk' N)
  apply hgN
  have h3 := DFunLike.congr_fun hφ g
  rw [show c φ g = φ (f g) from rfl, hg, map_one] at h3
  exact h3.symm
