import OMAStatements.S_mo_437711
import Mathlib

/-!
Permutation of coordinates is continuous by the product topology.
Projection to the second factor detects any stabilizer.
-/

open OMA.S_mo_437711 in
theorem OMA.solution : type_of% @OMA.S_mo_437711.main := by
  intro n X E _ _ _
  have hc (σ : Equiv.Perm (Fin n)) : Continuous (permAction (X := X) σ) :=
    continuous_pi fun i => continuous_apply (σ⁻¹ i)
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, hc, ?_, ?_⟩
  · intro h σ p hp
    exact h σ p.2 (congrArg Prod.snd hp)
  · intro h σ
    exact (hc σ |>.comp continuous_fst).prodMk ((h σ).comp continuous_snd)
