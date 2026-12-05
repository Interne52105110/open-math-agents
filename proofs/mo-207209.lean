import OMAStatements.S_mo_207209
import Mathlib

/-!
Since exp never vanishes, c + (f z - c) exp(g z) = c iff f z = c. The product rule gives the
derivative a exp(g x) + (f x - c) exp(g x) b, which is a exp(g x) because f x = c.
-/

theorem OMA.solution : type_of% @OMA.S_mo_207209.main := by
  intro f g c x a b hf hg hx ha
  refine ⟨fun z => ?_, ?_, mul_ne_zero ha (Real.exp_ne_zero _)⟩
  · rw [add_eq_left, mul_eq_zero, sub_eq_zero]
    exact ⟨fun h => h.resolve_right (Real.exp_ne_zero _), Or.inl⟩
  · exact (((hf.sub_const c).mul hg.exp).const_add c).congr_deriv (by rw [hx]; ring)
