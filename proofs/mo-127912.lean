import OMAStatements.S_mo_127912
import Mathlib

/-!
Part A: explicit witnesses; for (iii) take imaginary parts and cancel `τ.im ≠ 0`; for (iv) expand the
product and reduce `τ^2` with the quadratic relation.
Part B: compose the quotient map, the isomorphism and the reduction `ZMod N → ZMod p`; the image of `ω`
would be a root of `x^2 = a + b x` modulo `p`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_127912.main := by
  refine ⟨?_, ?_⟩
  · intro τ a b hτim hτ N _hN
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro z ⟨u, v, rfl⟩
      exact ⟨u, v * N, by push_cast; ring⟩
    · rintro z ⟨u, v, rfl⟩
      exact ⟨v, u, 0, by push_cast; ring⟩
    · intro k
      constructor
      · rintro ⟨u, v, h⟩
        have h2 := congrArg Complex.im h
        simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.intCast_im,
          Complex.intCast_re, Complex.natCast_im, Complex.natCast_re] at h2
        have h3 : ((k : ℝ) - v * N) * τ.im = 0 := by linear_combination h2
        rcases mul_eq_zero.mp h3 with h4 | h4
        · have h5 : (k : ℝ) = v * N := by linarith
          have h6 : k = v * N := by exact_mod_cast h5
          exact ⟨v, by rw [h6]; ring⟩
        · exact absurd h4 hτim.ne'
      · rintro ⟨m, rfl⟩
        exact ⟨0, m, by push_cast; ring⟩
    · intro c
      constructor
      · intro h
        have := h 1 ⟨1, 0, by push_cast; ring⟩
        rwa [mul_one] at this
      · rintro ⟨u, v, rfl⟩ z ⟨u', v', rfl⟩
        refine ⟨u * u' + v * v' * N ^ 2 * a, u * v' + v * u' + v * v' * N * b, ?_⟩
        push_cast
        linear_combination ((v : ℂ) * v' * (N : ℂ) ^ 2) * hτ
  · rintro R _ ω a b p N _hp hpN hω hno ⟨I, ⟨f⟩⟩
    let g : R →+* ZMod p :=
      (ZMod.castHom hpN (ZMod p)).comp (f.toRingHom.comp (Ideal.Quotient.mk I))
    apply hno (g ω)
    rw [← map_pow, hω, map_add, map_mul, map_intCast, map_intCast]
