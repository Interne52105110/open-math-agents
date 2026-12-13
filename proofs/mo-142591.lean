import OMAStatements.S_mo_142591
import Mathlib

/-!
Left translation permutes the sum. For invariant inputs the sum is constant, and invariant factors pass through each summand.
-/

theorem OMA.solution : type_of% @OMA.S_mo_142591.main := by
  intro k B G _ _ _ _ _ _ _ hc
  let R : B →ₗ[k] B :=
    { toFun := fun b => (Fintype.card G : k)⁻¹ • ∑ g : G, g • b
      map_add' := by intro x y; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        have he (g : G) : g • (c • x) = c • (g • x) := smul_comm _ _ _
        simp only [RingHom.id_apply, he, ← Finset.smul_sum]
        exact smul_comm _ _ _ }
  have hi (b : B) (g : G) : g • R b = R b := by
    change g • ((Fintype.card G : k)⁻¹ • ∑ t : G, t • b) = _
    rw [smul_comm, Finset.smul_sum]
    simp only [← mul_smul]
    exact congrArg ((Fintype.card G : k)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun t => t • b))
  have hf (a : B) (h : ∀ g : G, g • a = a) : R a = a := by
    change (Fintype.card G : k)⁻¹ • (∑ g : G, g • a) = a
    simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      inv_smul_smul₀ hc]
  refine ⟨R, fun _ => rfl, hi, hf, fun b => hf _ (hi b), ?_⟩
  intro a b h
  change (Fintype.card G : k)⁻¹ • (∑ g : G, g • (a * b)) =
    a * ((Fintype.card G : k)⁻¹ • ∑ g : G, g • b)
  simp only [smul_mul', h, ← Finset.mul_sum, mul_smul_comm]
