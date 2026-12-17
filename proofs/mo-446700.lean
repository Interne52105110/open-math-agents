import OMAStatements.S_mo_446700
import Mathlib

/-!
Use the discrete Lie group of integer units and the trivial subgroup.
Paths in either the group or its coset space are constant, so the component
of minus one cannot fix the identity coset even up to homotopy.
-/

open scoped Manifold ContDiff in
open OMA.S_mo_446700 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446700.main) := by
  intro h
  let E := Fin 0 → ℝ
  let _ : ChartedSpace E ℤˣ := ChartedSpace.ofDiscreteTopology
  let _ : LieGroup 𝓘(ℝ, E) ∞ ℤˣ :=
    { toIsManifold := IsManifold.of_discreteTopology _
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  let H : Subgroup ℤˣ := ⊥
  have hd : DiscreteTopology (ℤˣ ⧸ H) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  have he {X : Type} [TopologicalSpace X] [DiscreteTopology X] {x y : X}
      (p : Path x y) : x = y := by
    exact p.source.symm.trans ((PreconnectedSpace.constant inferInstance p.continuous).trans p.target)
  obtain ⟨g, hg, f, hf, ⟨F⟩⟩ :=
    h E ℤˣ H (isClosed_discrete _) (ZerothHomotopy.mk (-1 : ℤˣ))
  have hj : Joined g (-1 : ℤˣ) := Quotient.exact hg
  obtain ⟨p⟩ := hj
  have e := (he (F.evalAt (QuotientGroup.mk (1 : ℤˣ)))).trans hf
  change (QuotientGroup.mk (g * 1) : ℤˣ ⧸ H) = QuotientGroup.mk 1 at e
  have hm := QuotientGroup.eq.mp e
  rw [he p] at hm
  norm_num [H] at hm
