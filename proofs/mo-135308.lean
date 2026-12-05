import OMAStatements.S_mo_135308
import Mathlib

/-!
Counterexample in dimension zero: the permutation group of Fin 3 acting on Fin 3, both discrete
and charted over the trivial space Fin 0 → ℝ. Every requirement holds trivially (all determinants
are determinants of endomorphisms of the zero space, hence 1). The stabilizer of 2 is a nontrivial
closed subgroup, 2 lies in its orbit type, and the codimension is 0 - 0 = 0 < 2.
-/

open scoped ContDiff Manifold in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135308.main) := by
  intro h
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  let _ : ChartedSpace (Fin 0 → ℝ) (Equiv.Perm (Fin 3)) := ChartedSpace.ofDiscreteTopology
  let _ : ChartedSpace (Fin 0 → ℝ) (Fin 3) := ChartedSpace.ofDiscreteTopology
  have hMG : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ (Equiv.Perm (Fin 3)) :=
    IsManifold.of_discreteTopology _
  have _ : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ (Fin 3) := IsManifold.of_discreteTopology _
  have _ : LieGroup 𝓘(ℝ, Fin 0 → ℝ) ∞ (Equiv.Perm (Fin 3)) :=
    { toIsManifold := hMG
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  have orient : OMA.S_mo_135308.preservesOrientation (n := 0) (G := Equiv.Perm (Fin 3))
      (M := Fin 3) :=
    ⟨fun x => chartAt (Fin 0 → ℝ) x,
      fun x => ⟨mem_chart_source _ x, IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Fin 0 → ℝ)) (n := ∞) x⟩,
      fun _ _ _ _ _ _ => by
        rw [LinearMap.det_eq_one_of_subsingleton]
        exact one_pos⟩
  have hne : MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) ≠ ⊥ := by
    intro hH
    have h1 : Equiv.swap (0 : Fin 3) 1 ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) := by
      rw [MulAction.mem_stabilizer_iff]
      decide
    rw [hH, Subgroup.mem_bot] at h1
    exact absurd h1 (by decide)
  have hx : (2 : Fin 3) ∈ OMA.S_mo_135308.orbitType
      (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) :=
    ⟨1, fun k => by rw [MulAction.mem_stabilizer_iff, one_mul, inv_one, mul_one]⟩
  have := h 0 0 (Equiv.Perm (Fin 3)) (Fin 3) contMDiff_of_discreteTopology orient
    (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) (isClosed_discrete _) hne 2 hx
  omega
