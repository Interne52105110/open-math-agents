import OMAStatements.S_mo_196264
import Mathlib

/-!
Write `c y z` for the unique `g` with `g • y = z`. Then `c y y = 1`. For `z = h • y`, the element
`g = c y (σ • y)` satisfies `g • z = h • g • y = h • σ • y = σ • z`, because `G` is commutative and
the two actions commute; so `c z (σ • z) = g`. Finally `(c y (σ • y) * c y (τ • y)) • y =
c y (σ • y) • τ • y = c (τ • y) (σ • τ • y) • τ • y = (σ * τ) • y`, so `σ ↦ c y (σ • y)` is a
homomorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_196264.main := by
  intro G _ T _ Γ _ _ _ hT
  have hspec : ∀ y z : T, OMA.S_mo_196264.coordinate hT y z • y = z :=
    fun y z => (Classical.choose_spec (hT y z)).1
  have huniq : ∀ (y z : T) (g : G), g • y = z → g = OMA.S_mo_196264.coordinate hT y z :=
    fun y z g h => (Classical.choose_spec (hT y z)).2 g h
  have hself : ∀ y : T, OMA.S_mo_196264.coordinate hT y y = 1 :=
    fun y => (huniq y y 1 (one_smul G y)).symm
  have hind : ∀ (y z : T) (σ : Γ), OMA.S_mo_196264.coordinate hT y (σ • y) =
      OMA.S_mo_196264.coordinate hT z (σ • z) := by
    intro y z σ
    apply huniq
    have hz := hspec y z
    calc OMA.S_mo_196264.coordinate hT y (σ • y) • z
        = OMA.S_mo_196264.coordinate hT y (σ • y) •
            (OMA.S_mo_196264.coordinate hT y z • y) := by rw [hz]
      _ = OMA.S_mo_196264.coordinate hT y z •
            (OMA.S_mo_196264.coordinate hT y (σ • y) • y) := by
          rw [← mul_smul, mul_comm, mul_smul]
      _ = OMA.S_mo_196264.coordinate hT y z • (σ • y) := by rw [hspec y (σ • y)]
      _ = σ • (OMA.S_mo_196264.coordinate hT y z • y) := (smul_comm σ _ y).symm
      _ = σ • z := by rw [hz]
  refine ⟨fun y σ => ?_, hind, fun y => ?_⟩
  · rw [hself, hself, inv_one, one_mul]
  · refine ⟨{ toFun := fun σ => OMA.S_mo_196264.coordinate hT y (σ • y)
              map_one' := ?_
              map_mul' := ?_ }, fun σ => rfl⟩
    · show OMA.S_mo_196264.coordinate hT y ((1 : Γ) • y) = 1
      rw [one_smul, hself]
    · intro σ τ
      show OMA.S_mo_196264.coordinate hT y ((σ * τ) • y) =
        OMA.S_mo_196264.coordinate hT y (σ • y) * OMA.S_mo_196264.coordinate hT y (τ • y)
      symm
      apply huniq
      rw [mul_smul (OMA.S_mo_196264.coordinate hT y (σ • y))
        (OMA.S_mo_196264.coordinate hT y (τ • y)) y, hspec y (τ • y), mul_smul σ τ y,
        hind y (τ • y) σ]
      exact hspec _ _
