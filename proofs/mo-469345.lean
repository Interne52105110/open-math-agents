import OMAStatements.S_mo_469345
import Mathlib

/-!
Undo the shear by multiplying by the first coordinate. Commutativity gives multiplicativity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_469345.main := by
  intro G _ H
  let e : G × G ≃* G × G :=
    { toFun := fun p => (p.1, p.1⁻¹ * p.2)
      invFun := fun p => (p.1, p.1 * p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      map_mul' := by
        intro p q
        simp only [Prod.fst_mul, Prod.snd_mul, mul_inv_rev]
        exact Prod.ext rfl (by change q.1⁻¹ * p.1⁻¹ * (p.2 * q.2) = (p.1⁻¹ * p.2) * (q.1⁻¹ * q.2); ac_rfl) }
  refine ⟨e, fun _ _ => rfl, ?_⟩
  intro h g g'
  exact Prod.ext rfl (show ((h : G) * g)⁻¹ * ((h : G) * g') = g⁻¹ * g' by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left])
