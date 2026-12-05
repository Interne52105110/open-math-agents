import OMAStatements.S_mo_289167
import Mathlib

/-!
ModuleCat R is abelian, hence balanced, and an equivalence transports this to TopModuleCat R.
But in TopModuleCat R the unit of the forget/indiscrete adjunction at R (discrete topology) is the
identity map from R with the discrete topology to R with the indiscrete topology: it is mono and epi
but not an isomorphism, since its inverse would make {0} open in the indiscrete topology.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_289167.main := by
  intro R _ _ _ _ ⟨E⟩
  let X : TopModuleCat R := TopModuleCat.of R R
  let η := (TopModuleCat.indiscreteAdj R).unit.app X
  have hmono : Mono η := ⟨fun g h hgh =>
    ConcreteCategory.hom_ext g h (fun x => ConcreteCategory.congr_hom hgh x)⟩
  have hepi : Epi η := ⟨fun g h hgh =>
    ConcreteCategory.hom_ext g h (fun x => ConcreteCategory.congr_hom hgh x)⟩
  have : IsIso (E.functor.map η) := isIso_of_mono_of_epi _
  have : IsIso η := isIso_of_reflects_iso η E.functor
  let f : R → R := fun x => ConcreteCategory.hom (inv η) x
  have hid : ∀ x : R, f x = x := fun x => ConcreteCategory.congr_hom (IsIso.hom_inv_id η) x
  have hc : @Continuous R R ⊤ _ f := (ConcreteCategory.hom (inv η)).continuous
  have ho : @IsOpen R ⊤ (f ⁻¹' {0}) := @Continuous.isOpen_preimage R R ⊤ _ f hc _ (isOpen_discrete _)
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h | h
  · have h0 : (0 : R) ∈ f ⁻¹' {0} := hid 0
    rw [h] at h0
    simp at h0
  · have h1 : (1 : R) ∈ f ⁻¹' {0} := by
      rw [h]
      exact Set.mem_univ _
    exact one_ne_zero ((hid 1).symm.trans (h1 : f 1 = 0))
