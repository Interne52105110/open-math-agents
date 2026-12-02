import OMAStatements.S_mo_279406
import Mathlib

/-!
The polynomials F and G are the division polynomials of the universal Weierstrass curve over
the integer polynomial ring in five variables, and Mathlib's map_Φ and map_ΨSq give the
specialization. The degrees and leading coefficients are Mathlib's natDegree_Φ, leadingCoeff_Φ,
natDegree_ΨSq and leadingCoeff_ΨSq.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279406.main := by
  intro n _
  constructor
  · obtain ⟨U, hU⟩ : ∃ U : WeierstrassCurve (MvPolynomial (Fin 5) ℤ),
        U = ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3,
          MvPolynomial.X 4⟩ := ⟨_, rfl⟩
    refine ⟨U.Φ n, U.ΨSq n, fun K _ W => ?_⟩
    have hW : U.map (MvPolynomial.eval₂Hom (Int.castRingHom K)
        ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]) = W := by
      subst hU
      ext <;> simp
    have h1 := WeierstrassCurve.map_Φ U (MvPolynomial.eval₂Hom (Int.castRingHom K)
        ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]) n
    have h2 := WeierstrassCurve.map_ΨSq U (MvPolynomial.eval₂Hom (Int.castRingHom K)
        ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]) n
    rw [hW] at h1 h2
    exact ⟨h1, h2⟩
  · intro K _ W
    refine ⟨by simp [WeierstrassCurve.natDegree_Φ], WeierstrassCurve.leadingCoeff_Φ W n,
      fun hn => ?_⟩
    have hn' : ((n : ℤ) : K) ≠ 0 := by exact_mod_cast hn
    refine ⟨by rw [WeierstrassCurve.natDegree_ΨSq W hn', Int.natAbs_natCast], ?_⟩
    rw [WeierstrassCurve.leadingCoeff_ΨSq W hn', Int.cast_natCast]
