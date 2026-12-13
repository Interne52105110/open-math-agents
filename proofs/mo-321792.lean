import OMAStatements.S_mo_321792
import Mathlib

/-!
Use the fraction ring action on automorphisms. Ring homomorphisms from
the fraction field are determined by their restriction to the domain.
-/

theorem OMA.solution : type_of% @OMA.S_mo_321792.main := by
  intro R _ _
  let Φ := IsFractionRing.ringEquivOfRingEquivHom R (FractionRing R)
  refine ⟨Φ, IsFractionRing.ringEquivOfRingEquivHom_injective R (FractionRing R), ?_⟩
  intro σ
  have he (r : R) : Φ σ (algebraMap R (FractionRing R) r) =
      algebraMap R (FractionRing R) (σ r) := by
    simp [Φ]
  refine ⟨he, fun τ ht => ?_⟩
  have hh : τ.toRingHom = (Φ σ).toRingHom :=
    IsFractionRing.ringHom_ext (A := R) (fun r => (ht r).trans (he r).symm)
  exact RingEquiv.ext fun x => RingHom.congr_fun hh x
