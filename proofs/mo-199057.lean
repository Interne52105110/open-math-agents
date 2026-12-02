import OMAStatements.S_mo_199057
import Mathlib

/-!
For a faithfully flat algebra the extension of ideals is injective, and it is monotone, hence
strictly monotone. A strictly monotone map into a poset satisfying the ascending chain condition
forces that condition on its source. Applied to the completion, which is Noetherian, this shows
that the ideals of the local ring satisfy the ascending chain condition.
-/

theorem OMA.solution : type_of% @OMA.S_mo_199057.main := by
  intro A _ _ _ hN hF
  have hinj : Function.Injective
      (Ideal.map (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A))) :=
    @Ideal.map_injective_of_faithfullyFlat A (AdicCompletion (IsLocalRing.maximalIdeal A) A)
      _ _ _ hF
  have hmono : StrictMono
      (Ideal.map (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A))) :=
    Monotone.strictMono_of_injective (fun _ _ h => Ideal.map_mono h) hinj
  have hwf : WellFoundedGT (Ideal (AdicCompletion (IsLocalRing.maximalIdeal A) A)) :=
    isNoetherian_iff'.1 hN
  exact isNoetherian_iff'.2 hmono.wellFoundedGT
