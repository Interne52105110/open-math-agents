import OMAStatements.S_mo_452244
import Mathlib

/-!
The pullback `ρ.comp r` has character `g ↦ χ(r g)`, which agrees with `χ` on `H` when `r` is a
retraction. The tensor product of `ρ.comp r` with the dual of `ρ.comp t` has as value at `g` the
map `map (ρ (r g)) (transpose (ρ (t g⁻¹)))`, whose trace is the product of the traces.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_452244.main := by
  intro G _ _ H V _ _ _ ρ r t
  refine ⟨⟨ρ.comp r, fun g => rfl, fun hr h => ?_⟩, ⟨Representation.tprod (ρ.comp r : Representation ℂ G V)
    (Representation.dual (ρ.comp t : Representation ℂ G V)), fun g => ?_⟩⟩
  · show ρ.character (r h) = ρ.character h
    rw [hr h]
  · show LinearMap.trace ℂ (V ⊗[ℂ] Module.Dual ℂ V)
        (TensorProduct.map (ρ (r g)) (Module.Dual.transpose (R := ℂ) (ρ (t g⁻¹)))) =
      LinearMap.trace ℂ V (ρ (r g)) * LinearMap.trace ℂ V (ρ (t g)⁻¹)
    rw [LinearMap.trace_tensorProduct', LinearMap.trace_transpose', map_inv t g]
