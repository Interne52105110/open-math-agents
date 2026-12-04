import OMAStatements.S_mo_237879
import Mathlib

/-!
Both sides are A-linear in `w`, and they agree on the generators `D f` of the Kähler
differentials, so they agree everywhere (`Derivation.liftKaehlerDifferential_unique`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_237879.main := by
  intro A V F _ _ _ _ _ _ act pair geom h w l
  let Z := act.symm (KaehlerDifferential.linearMapEquivDerivation ℝ A l)
  let φ : KaehlerDifferential ℝ A →ₗ[A] A :=
    { toFun := fun w => pair (geom w) Z
      map_add' := by intro a b; simp
      map_smul' := by intro c a; simp }
  have hφl : φ = l := by
    apply Derivation.liftKaehlerDifferential_unique
    ext f
    change pair (geom (KaehlerDifferential.D ℝ A f)) Z = l (KaehlerDifferential.D ℝ A f)
    rw [h]
    simp only [Z, LinearEquiv.apply_symm_apply]
    rfl
  exact LinearMap.congr_fun hφl w
