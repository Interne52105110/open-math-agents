import OMAStatements.S_mo_182953
import Mathlib

/-!
The statement is false as formalised. Take the trivial group `Unit` acting trivially on the
sphere, its Haar measure, `n = 1`, `ρ = 1` (unitary, continuous, irreducible since the space
`Fin 1 → ℂ` is one-dimensional) and `f` the constant identity matrix. Then the integral is
`μ.real univ • 1` with `μ.real univ > 0`, an invertible matrix, for every point `x`.
-/

open scoped Matrix.Norms.Elementwise in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182953.main) := by
  intro H
  let A : MulAction Unit OMA.S_mo_182953.SphereTwo :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have irr : ∀ W : Submodule ℂ (Fin 1 → ℂ), W = ⊥ ∨ W = ⊤ := by
    intro W
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hW
      have hv0' : v 0 ≠ 0 := by
        intro h0
        apply hv0
        funext i
        rw [Subsingleton.elim i 0]
        exact h0
      rw [eq_top_iff]
      intro u _
      have hu : u = (u 0 / v 0) • v := by
        funext i
        rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv0']
      rw [hu]
      exact W.smul_mem _ hv
  have hr : (MeasureTheory.Measure.haar : MeasureTheory.Measure Unit).real Set.univ ≠ 0 := by
    rw [MeasureTheory.measureReal_def]
    exact ENNReal.toReal_ne_zero.2
      ⟨isOpen_univ.measure_ne_zero _ Set.univ_nonempty, MeasureTheory.measure_ne_top _ _⟩
  obtain ⟨x, hx⟩ := @H Unit _ _ _ _ _ _ A ⟨continuous_snd⟩ MeasureTheory.Measure.haar
    inferInstance 1 1 one_pos continuous_of_discreteTopology
    (fun g => by rw [MonoidHom.one_apply]; exact one_mem _) (fun W _ => irr W)
    (ContinuousMap.const _ 1)
  simp only [MonoidHom.one_apply, ContinuousMap.const_apply, one_mul] at hx
  rw [MeasureTheory.integral_const] at hx
  exact hx (IsUnit.smul (Units.mk0 _ hr) isUnit_one)
