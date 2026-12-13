import OMAStatements.S_mo_356622
import Mathlib

/-!
Exchange the finite sums and reindex by translation. The operator is
a sum of scalar multiples of isometric translates, so use the triangle inequality.
-/

open OMA.S_mo_356622 in
theorem OMA.solution : type_of% @OMA.S_mo_356622.main := by
  intro G _ _
  refine ⟨?_, ?_, ?_⟩
  · intro g ρ f
    funext x
    unfold heckeOp OMA.S_mo_356622.trans
    exact Finset.sum_congr rfl fun s _ => by rw [show x + s - g = x - g + s by abel]
  · intro a b f
    funext x
    simp only [heckeOp, conv, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Fintype.sum_equiv (Equiv.addRight s)
    intro t
    change a s * (b t * f (x + s + t)) = a s * b (t + s - s) * f (x + (t + s))
    rw [add_sub_cancel_right, mul_assoc, add_comm t s, add_assoc]
  · intro ρ f
    let shift (s : G) := WithLp.toLp 2 (fun x => f (x + s))
    have hs (s : G) : ‖shift s‖ = ‖WithLp.toLp 2 f‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      exact congrArg Real.sqrt (Equiv.sum_comp (Equiv.addRight s) (fun x => ‖f x‖ ^ 2))
    have he : WithLp.toLp 2 (heckeOp ρ f) = ∑ s : G, ρ s • shift s := by
      apply (WithLp.equiv 2 (G → ℂ)).injective
      change heckeOp ρ f = WithLp.ofLp (∑ s : G, ρ s • shift s)
      rw [WithLp.ofLp_sum]
      funext x
      rw [Finset.sum_apply]
      rfl
    rw [he, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [norm_smul, hs]
