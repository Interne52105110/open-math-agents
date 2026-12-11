import OMAStatements.S_mo_24723
import Mathlib

/-!
Direct verification. Associativity uses the two action axioms; the left identity uses `1 . n = n`;
`(1, 1)` is a right identity iff `x * (a . 1) = x` for all `a, x`, i.e. iff `a . 1 = 1`;
and `a . 1 = 1` is exactly what is missing for `m ↦ (m . -)` to be a monoid homomorphism
into `Monoid.End M`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_24723.main := by
  intro N M _ _ act h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
    show (a * b * c, x * act a y * act (a * b) z) = (a * (b * c), x * act a (y * act b z))
    rw [h1, h3, mul_assoc, mul_assoc]
  · rintro ⟨a, x⟩
    show (1 * a, 1 * act 1 x) = (a, x)
    rw [one_mul, one_mul, h2]
  · constructor
    · intro h m
      have h4 := congrArg Prod.snd (h (m, 1))
      exact (one_mul _).symm.trans h4
    · rintro h ⟨a, x⟩
      show (a * 1, x * act a 1) = (a, x)
      rw [mul_one, h a, mul_one]
  · constructor
    · intro h
      exact ⟨{ toFun := fun m => { toFun := act m, map_one' := h m, map_mul' := h3 m }
               map_one' := MonoidHom.ext fun n => h2 n
               map_mul' := fun m m' => MonoidHom.ext fun n => h1 m m' n }, fun m n => rfl⟩
    · rintro ⟨φ, hφ⟩ m
      rw [← hφ m 1, map_one]
