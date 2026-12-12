import OMAStatements.S_mo_34766
import Mathlib

/-!
Test multiplication on opposite factors and use reversal of products under inversion.
-/

theorem OMA.solution : type_of% @OMA.S_mo_34766.main := by
  intro G _
  constructor
  · constructor
    · intro h
      refine ⟨⟨⟨fun p => p.1 * p.2, one_mul _⟩, ?_⟩, fun _ => rfl⟩
      rintro ⟨a,b⟩ ⟨c,d⟩
      change a * c * (b * d) = a * b * (c * d)
      rw [mul_assoc, ← mul_assoc c, h c b, mul_assoc b, mul_assoc]
    · rintro ⟨m, hm⟩ x y
      simpa [hm] using m.map_mul (1,y) (x,1)
  · constructor
    · intro h
      exact ⟨⟨⟨fun x => x⁻¹, inv_one⟩, fun x y => (mul_inv_rev x y).trans (h _ _)⟩,
        fun _ => rfl⟩
    · rintro ⟨i, hi⟩ x y
      simpa [hi] using i.map_mul y⁻¹ x⁻¹
