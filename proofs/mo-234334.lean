import OMAStatements.S_mo_234334
import Mathlib

/-!
Pseudo-division by G := g.map C, whose leading coefficient is C c with c := g.leadingCoeff.
By well-founded induction on the degree of f: if deg f < deg G stop; otherwise
C (C c) * f - G * (C lc(f) * X ^ (deg f - deg g)) has smaller degree. Multiplying by one more
factor C (C c) makes the exponent even, and evaluating at a root a of g kills G * q.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_234334.main := by
  intro f g hg
  have hc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
  have hCc : (C g.leadingCoeff : Polynomial ℤ) ≠ 0 := C_ne_zero.mpr hc
  have hGdeg : (g.map (C : ℤ →+* Polynomial ℤ)).degree = g.degree :=
    degree_map_eq_of_injective C_injective g
  have A : ∀ f : Polynomial (Polynomial ℤ), ∃ (j : ℕ) (q r : Polynomial (Polynomial ℤ)),
      C (C (g.leadingCoeff ^ j)) * f = g.map (C : ℤ →+* Polynomial ℤ) * q + r ∧
      r.degree < (g.map (C : ℤ →+* Polynomial ℤ)).degree := by
    intro f
    refine Polynomial.degree_lt_wf.induction (C := fun f : Polynomial (Polynomial ℤ) =>
      ∃ (j : ℕ) (q r : Polynomial (Polynomial ℤ)),
        C (C (g.leadingCoeff ^ j)) * f = g.map (C : ℤ →+* Polynomial ℤ) * q + r ∧
        r.degree < (g.map (C : ℤ →+* Polynomial ℤ)).degree) f ?_
    intro f ih
    by_cases hf : f.degree < (g.map (C : ℤ →+* Polynomial ℤ)).degree
    · exact ⟨0, 0, f, by rw [pow_zero, map_one, map_one, one_mul, mul_zero, zero_add], hf⟩
    · rw [not_lt, hGdeg] at hf
      have hf0 : f ≠ 0 := by
        intro h0
        rw [h0, degree_zero, le_bot_iff, degree_eq_bot] at hf
        exact hg hf
      have hnat : g.natDegree ≤ f.natDegree := natDegree_le_natDegree hf
      have hlf : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
      have hdeg : (C (C g.leadingCoeff) * f).degree =
          (g.map (C : ℤ →+* Polynomial ℤ) * (C f.leadingCoeff * X ^ (f.natDegree - g.natDegree))).degree := by
        rw [degree_C_mul hCc, degree_mul, hGdeg, degree_C_mul_X_pow _ hlf, degree_eq_natDegree hg,
          degree_eq_natDegree hf0, ← Nat.cast_add]
        congr 1
        omega
      have hlc : (C (C g.leadingCoeff) * f).leadingCoeff =
          (g.map (C : ℤ →+* Polynomial ℤ) * (C f.leadingCoeff * X ^ (f.natDegree - g.natDegree))).leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C_mul_X_pow,
          leadingCoeff_map_of_injective C_injective]
      have hlt := degree_sub_lt_left hdeg (mul_ne_zero (C_ne_zero.mpr hCc) hf0) hlc
      rw [degree_C_mul hCc] at hlt
      obtain ⟨j, q, r, hj, hr⟩ := ih _ hlt
      refine ⟨j + 1, q + C (C (g.leadingCoeff ^ j)) *
        (C f.leadingCoeff * X ^ (f.natDegree - g.natDegree)), r, ?_, hr⟩
      rw [pow_succ, map_mul, map_mul]
      linear_combination hj
  obtain ⟨j, q, r, hj, hr⟩ := A f
  have B : ∃ (k : ℕ) (q r : Polynomial (Polynomial ℤ)),
      C (C (g.leadingCoeff ^ (2 * k))) * f = g.map (C : ℤ →+* Polynomial ℤ) * q + r ∧
      r.degree < (g.map (C : ℤ →+* Polynomial ℤ)).degree := by
    rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k, q, r, ?_, hr⟩
      rw [← two_mul] at hk
      rw [← hk]
      exact hj
    · refine ⟨k + 1, C (C g.leadingCoeff) * q, C (C g.leadingCoeff) * r, ?_, ?_⟩
      · have h2 : 2 * (k + 1) = j + 1 := by omega
        rw [h2, pow_succ, map_mul, map_mul]
        linear_combination C (C g.leadingCoeff) * hj
      · rw [degree_C_mul hCc]
        exact hr
  obtain ⟨k, q, r, hk, hr⟩ := B
  refine ⟨k, q, r, hk, hGdeg ▸ hr, ?_⟩
  intro a b ha
  have hcomp : (eval₂RingHom (Int.castRingHom ℝ) b).comp (C : ℤ →+* Polynomial ℤ) =
      Int.castRingHom ℝ := RingHom.ext_int _ _
  have hev := congrArg (fun p => p.eval₂ (eval₂RingHom (Int.castRingHom ℝ) b) a) hk
  simp only [eval₂_mul, eval₂_add, eval₂_C, eval₂_map, hcomp, ha, zero_mul, zero_add,
    coe_eval₂RingHom] at hev
  exact hev.symm.trans (by rw [map_pow, eq_intCast])
