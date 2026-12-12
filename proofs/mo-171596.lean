import OMAStatements.S_mo_171596
import Mathlib

/-!
Each equality is a membership in the defining ideal, checked with explicit coefficients
via `Ideal.mem_span_pair`. The two inequalities use ring maps out of the quotients:
`X ↦ 2` into `ZMod 4` for the cohomology ring and `X ↦ 14` into `ZMod 16` for K-theory.
-/

theorem OMA.solution : type_of% @OMA.S_mo_171596.main := by
  intro x y
  have hmem : ∀ (a b p : Polynomial ℤ), (∃ c d : Polynomial ℤ, c * a + d * b = p) →
      p ∈ Ideal.span ({a, b} : Set (Polynomial ℤ)) := fun _ _ _ h => Ideal.mem_span_pair.mpr h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ : ∃ φ : Polynomial ℤ →+* ZMod 4, φ Polynomial.X = 2 :=
      ⟨Polynomial.eval₂RingHom (Int.castRingHom _) 2, Polynomial.eval₂_X _ _⟩
    have e1 : φ (2 * Polynomial.X) = 0 := by
      rw [map_mul, map_ofNat, hφ]
      decide
    have e2 : φ (Polynomial.X ^ 4) = 0 := by
      rw [map_pow, hφ]
      decide
    have hI : ∀ p ∈ Ideal.span ({2 * Polynomial.X, Polynomial.X ^ 4} : Set (Polynomial ℤ)),
        φ p = 0 := by
      intro p hp
      obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hp
      rw [map_add, map_mul φ c, map_mul φ d, e1, e2, mul_zero, mul_zero, add_zero]
    have hx : Ideal.Quotient.lift _ φ hI x = 2 := (Ideal.Quotient.lift_mk _ _ _).trans hφ
    intro h
    rw [h, map_zero] at hx
    exact absurd hx (by decide)
  · have h := Ideal.Quotient.eq.mpr (hmem (2 * Polynomial.X) (Polynomial.X ^ 4)
      ((1 + Polynomial.X) ^ 4 - 1)
      ⟨2 + 3 * Polynomial.X + 2 * Polynomial.X ^ 2, 1, by ring⟩)
    simpa only [map_pow, map_add, map_one] using h
  · have h := Ideal.Quotient.eq.mpr (hmem (Polynomial.X ^ 2 + 2 * Polynomial.X)
      (Polynomial.X ^ 4) (Polynomial.X ^ 2 - (-2 * Polynomial.X)) ⟨1, 0, by ring⟩)
    simpa only [map_pow, map_mul, map_neg, map_ofNat] using h
  · have h := Ideal.Quotient.eq.mpr (hmem (Polynomial.X ^ 2 + 2 * Polynomial.X)
      (Polynomial.X ^ 4) (Polynomial.X ^ 4 - 0) ⟨0, 1, by ring⟩)
    simpa only [map_pow, map_zero] using h
  · have h := Ideal.Quotient.eq.mpr (hmem (Polynomial.X ^ 2 + 2 * Polynomial.X)
      (Polynomial.X ^ 4) (8 * Polynomial.X - 0)
      ⟨Polynomial.X ^ 2 - 2 * Polynomial.X + 4, -1, by ring⟩)
    simpa only [map_mul, map_ofNat, map_zero] using h
  · obtain ⟨φ, hφ⟩ : ∃ φ : Polynomial ℤ →+* ZMod 16, φ Polynomial.X = 14 :=
      ⟨Polynomial.eval₂RingHom (Int.castRingHom _) 14, Polynomial.eval₂_X _ _⟩
    have e1 : φ (Polynomial.X ^ 2 + 2 * Polynomial.X) = 0 := by
      rw [map_add, map_pow, map_mul, map_ofNat, hφ]
      decide
    have e2 : φ (Polynomial.X ^ 4) = 0 := by
      rw [map_pow, hφ]
      decide
    have hI : ∀ p ∈ Ideal.span ({Polynomial.X ^ 2 + 2 * Polynomial.X, Polynomial.X ^ 4} :
        Set (Polynomial ℤ)), φ p = 0 := by
      intro p hp
      obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hp
      rw [map_add, map_mul φ c, map_mul φ d, e1, e2, mul_zero, mul_zero, add_zero]
    have hy : Ideal.Quotient.lift _ φ hI y = 14 := (Ideal.Quotient.lift_mk _ _ _).trans hφ
    intro h
    have h2 := congrArg (Ideal.Quotient.lift _ φ hI) h
    rw [map_mul, map_ofNat, hy, map_zero] at h2
    exact absurd h2 (by decide)
