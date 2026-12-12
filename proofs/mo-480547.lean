import OMAStatements.S_mo_480547
import Mathlib

/-!
Continuous additive maps are real linear. A nonzero value would put an irrational in the rational image.
-/

theorem OMA.solution : type_of% @OMA.S_mo_480547.main := by
  constructor
  · intro f hf c x
    exact map_real_smul f hf c x
  · intro f hf x
    let g : ℝ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp f
    by_contra hx
    have hn : (f x : ℝ) ≠ 0 := by exact_mod_cast hx
    let c := Real.sqrt 2 / (f x : ℝ)
    have he : (f (c * x) : ℝ) = c * (f x : ℝ) := map_real_smul g hf c x
    exact irrational_sqrt_two ⟨f (c * x), he.trans (div_mul_cancel₀ _ hn)⟩
