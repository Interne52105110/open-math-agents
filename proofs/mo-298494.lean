import OMAStatements.S_mo_298494
import Mathlib

/-!
Doubling a configuration preserves its orbit and doubles every difference.
An injective configuration has nonzero differences at distinct indices.
-/

open OMA.S_mo_298494 in
theorem OMA.solution : type_of% @OMA.S_mo_298494.main := by
  intro i j hij
  rintro ⟨f, hf⟩
  let z : Configuration := ⟨fun k => (k.val : ℂ), fun a b h =>
    Fin.ext (Nat.cast_injective (R := ℂ) h)⟩
  let w : Configuration := ⟨fun k => 2 * z.val k, fun _ _ h =>
    z.property (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h)⟩
  have he : orbit z = orbit w :=
    Quot.sound (show AffineRelated z w from ⟨2, 0, by norm_num, fun _ => (add_zero _).symm⟩)
  have e := (hf z).symm.trans ((congrArg f he).trans (hf w))
  change z.val i - z.val j = 2 * z.val i - 2 * z.val j at e
  apply hij
  apply z.property
  linear_combination -e
