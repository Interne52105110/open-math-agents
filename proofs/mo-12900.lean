import OMAStatements.S_mo_12900
import Mathlib

/-!
Fix a target point q. The function t ↦ ‖f t - q‖ ^ 2 takes equal values at a and b,
so by Rolle its derivative 2 * ⟪f c - q, f' c⟫ vanishes at some c. Then q - f c is
normal to the curve at c and f c + (q - f c) = q.
-/

theorem OMA.solution : type_of% @OMA.S_mo_12900.main := by
  intro E _ _ _ f hf _ a b hab hfab q
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hg : ∀ t, HasDerivAt (fun s => ‖f s - q‖ ^ 2) (2 * inner ℝ (f t - q) (deriv f t)) t :=
    fun t => ((hd t).hasDerivAt.sub_const q).norm_sq
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_zero hab
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (by simp only [hfab])
    (fun t _ => hg t)
  have hperp : inner ℝ (q - f c) (deriv f c) = 0 := by
    have h1 : inner ℝ (f c - q) (deriv f c) = 0 := by linarith
    rw [← neg_sub, inner_neg_left, h1, neg_zero]
  exact ⟨⟨(c, q - f c), hperp⟩, add_sub_cancel (f c) q⟩
