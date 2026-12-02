import OMAStatements.S_mo_368023
import Mathlib

/-!
Take the cochain with value `-1` exactly at `(1, 1, 1)`, defined over the units of the integers
and mapped to the units of the complex numbers. The cocycle identity and the triviality of the
skew map are finite checks over the integer units, transported by the unit map. If the cochain
were a coboundary of `e`, the equations at `(1, 0, 0)` and `(0, 0, 1)` give
`e 0 0 = e 1 0` and `e 0 1 = e 0 0`, and then the equation at `(1, 1, 1)` reads `-1 = 1`.
-/

def mo_368023_D (a b c : ZMod 2) : ℤˣ := if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1

theorem OMA.solution : type_of% @OMA.S_mo_368023.main := by
  have key1 : ∀ a b c x : ZMod 2,
      mo_368023_D b c x * (mo_368023_D (a + b) c x)⁻¹ * mo_368023_D a (b + c) x *
        (mo_368023_D a b (c + x))⁻¹ * mo_368023_D a b c = 1 := by decide +kernel
  have key2 : ∀ a b c : ZMod 2,
      mo_368023_D a b c * (mo_368023_D a c b)⁻¹ * mo_368023_D b c a * (mo_368023_D b a c)⁻¹ *
        mo_368023_D c a b * (mo_368023_D c b a)⁻¹ = 1 := by decide +kernel
  have dA : mo_368023_D 1 1 1 = -1 := by decide +kernel
  have dB : mo_368023_D 1 0 0 = 1 := by decide +kernel
  have dC : mo_368023_D 0 0 1 = 1 := by decide +kernel
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide +kernel
  have hneg : Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (-1) = -1 := by
    ext
    simp
  refine ⟨fun a b c => Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (mo_368023_D a b c), ?_, ?_, ?_⟩
  · intro a b c x
    have h := congrArg (Units.map (Int.castRingHom ℂ : ℤ →* ℂ)) (key1 a b c x)
    simpa only [map_mul, map_inv, map_one] using h
  · intro a b c
    have h := congrArg (Units.map (Int.castRingHom ℂ : ℤ →* ℂ)) (key2 a b c)
    simpa only [map_mul, map_inv, map_one] using h
  · rintro ⟨e, he⟩
    have h1 := he 1 1 1
    have h2 := he 1 0 0
    have h3 := he 0 0 1
    simp only [dA, hneg, h11] at h1
    simp only [dB, map_one, add_zero] at h2
    simp only [dC, map_one, add_zero, zero_add] at h3
    rw [inv_mul_cancel_right] at h2
    have h2' : e 0 0 = e 1 0 := mul_inv_eq_one.mp h2.symm
    rw [mul_inv_cancel, one_mul] at h3
    have h3' : e 0 1 = e 0 0 := mul_inv_eq_one.mp h3.symm
    rw [h3', h2', inv_mul_cancel_right, mul_inv_cancel] at h1
    have h4 := congrArg Units.val h1
    norm_num at h4
