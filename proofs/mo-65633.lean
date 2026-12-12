import OMAStatements.S_mo_65633
import Mathlib

/-!
Apply the discriminant bound to the expectation of a square. Expand the centered square for the variance.
-/

theorem OMA.solution : type_of% @OMA.S_mo_65633.main := by
  intro A _ _ E h1 hp
  constructor
  · intro X Y
    have h (t : ℝ) : 0 ≤ E (X * X) * (t * t) + 2 * E (X * Y) * t + E (Y * Y) := by
      have ht := hp (t • X + Y)
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
        smul_eq_mul, mul_comm Y X] at ht
      linarith
    have hd := discrim_le_zero h
    unfold discrim at hd
    linarith
  · intro X
    have he : E ((X - E X • (1 : A)) * (X - E X • (1 : A))) = E (X * X) - (E X) ^ 2 := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        map_sub, map_smul, smul_eq_mul, h1]
      ring
    exact ⟨he, he ▸ hp (X - E X • (1 : A))⟩
