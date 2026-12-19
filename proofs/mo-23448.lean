import OMAStatements.S_mo_23448
import Mathlib

/-!
Evaluate naturality of the connecting map at the given element.
Localization is formally etale, so differentials commute with this base change.
-/

open OMA.S_mo_23448 CategoryTheory HomologicalComplex in
theorem OMA.solution : type_of% @OMA.S_mo_23448.main := by
  intro k _ _
  constructor
  · intro S T h h' φ n
    have e : connection h n ≫ homologyMap φ.τ₁ (n+1) =
        homologyMap φ.τ₃ n ≫ connection h' n :=
      HomologySequence.δ_naturality φ h h' n (n+1) rfl
    refine ⟨e, ?_⟩
    rintro x _ rfl hx
    have z := congrArg (fun f : S.X₃.homology n ⟶ T.X₁.homology (n+1) => f x) e
    change homologyMap φ.τ₁ (n+1) (connection h n x) =
      connection h' n (homologyMap φ.τ₃ n x) at z
    rw [← z, hx, map_zero]
  · intro A L _ _ _ _ _ _ _ _
    have := Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors A)
    refine ⟨KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A L, fun a => ?_⟩
    symm
    rw [← LinearEquiv.symm_apply_eq]
    exact KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k A L a
