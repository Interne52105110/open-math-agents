import OMAStatements.S_mo_304989
import Mathlib

/-!
Take for τ the bilinear pairing (t, a) ↦ trace (ρ a * t). Left multiplication by ρ a on the
endomorphism side becomes precomposition with right multiplication by a on the dual side, and
right multiplication by ρ a becomes precomposition with left multiplication by a (cyclicity of
the trace). The two Hochschild coboundaries are then matched term by term by linearity of τ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_304989.main := by
  intro k A M _ _ _ _ _ _ ρ
  obtain ⟨τ, hτ⟩ : ∃ τ : Module.End k M →ₗ[k] Module.Dual k A,
      ∀ t a, τ t a = LinearMap.trace k M (ρ a * t) :=
    ⟨LinearMap.mk₂ k (fun (t : Module.End k M) (a : A) => LinearMap.trace k M (ρ a * t))
      (fun _ _ _ => by rw [mul_add, map_add])
      (fun _ _ _ => by rw [mul_smul_comm, map_smul])
      (fun _ _ _ => by rw [map_add ρ, add_mul, map_add])
      (fun _ _ _ => by rw [map_smul ρ, smul_mul_assoc, map_smul]),
      fun _ _ => rfl⟩
  have hL : ∀ a t, τ (ρ a * t) = (τ t).comp (LinearMap.mulRight k a) := by
    intro a t
    refine LinearMap.ext fun b => ?_
    rw [hτ, LinearMap.comp_apply, hτ, LinearMap.mulRight_apply, map_mul ρ, mul_assoc]
  have hR : ∀ t a, τ (t * ρ a) = (τ t).comp (LinearMap.mulLeft k a) := by
    intro t a
    refine LinearMap.ext fun b => ?_
    rw [hτ, LinearMap.comp_apply, hτ, LinearMap.mulLeft_apply, ← mul_assoc,
      LinearMap.trace_mul_comm, map_mul ρ, mul_assoc]
  refine ⟨τ, hτ, ?_, fun a => by rw [hτ, mul_one]⟩
  intro n f x
  simp only [OMA.S_mo_304989.dDual, OMA.S_mo_304989.dEnd, OMA.S_mo_304989.delta,
    LinearMap.compMultilinearMap_apply, map_add, map_sum, map_smul, hL, hR]
