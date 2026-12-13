import OMAStatements.S_mo_77039
import Mathlib

/-!
Inversion fixes every element and reverses products.
The additive hypothesis kills multiplication by two, so scalars descend.
-/

theorem OMA.solution : type_of% @OMA.S_mo_77039.main := by
  constructor
  · intro G _ h x y
    have hi (g : G) : g⁻¹ = g := inv_eq_of_mul_eq_one_right (h g)
    calc
      x * y = (x * y)⁻¹ := (hi _).symm
      _ = y * x := by rw [mul_inv_rev, hi, hi]
  · intro A _ h
    exact ⟨AddCommGroup.zmodModule (n := 2) (fun x : A => by rw [two_smul, h])⟩
